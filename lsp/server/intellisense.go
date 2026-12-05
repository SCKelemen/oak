package server

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"unicode"
	"unicode/utf8"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// maxIntellisenseSourceBytes caps disk reads done by LSP helpers so special or
// oversized sibling files cannot exhaust memory or block the server.
const maxIntellisenseSourceBytes = 4 << 20

// referencesParams decodes textDocument/references requests.
type referencesParams struct {
	TextDocument struct {
		URI string `json:"uri"`
	} `json:"textDocument"`
	Position lsp.Position `json:"position"`
	Context  struct {
		IncludeDeclaration bool `json:"includeDeclaration"`
	} `json:"context"`
}

// wireParameterInformation is an LSP ParameterInformation.
type wireParameterInformation struct {
	Label string `json:"label"`
}

// wireSignatureInformation is an LSP SignatureInformation.
type wireSignatureInformation struct {
	Label         string                     `json:"label"`
	Documentation string                     `json:"documentation,omitempty"`
	Parameters    []wireParameterInformation `json:"parameters,omitempty"`
}

// wireSignatureHelp is an LSP SignatureHelp response.
type wireSignatureHelp struct {
	Signatures      []wireSignatureInformation `json:"signatures"`
	ActiveSignature int                        `json:"activeSignature"`
	ActiveParameter int                        `json:"activeParameter"`
}

// packageSourceFile pairs a source file path with its text and parsed AST.
type packageSourceFile struct {
	Path    string
	Text    string
	Program *ast.Program
}

// stdlibProgramCache caches parsed ASTs of embedded standard library packages.
var stdlibProgramCache sync.Map // map[string]*ast.Program

func parsedStdlibProgram(importPath, text string) *ast.Program {
	if cached, ok := stdlibProgramCache.Load(importPath); ok {
		return cached.(*ast.Program)
	}
	prog := parseProgram(text)
	if prog != nil {
		stdlibProgramCache.Store(importPath, prog)
	}
	return prog
}

// richBuiltinTypes lists every builtin type name highlighted as a type.
var richBuiltinTypes = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"i8": true, "i16": true, "i32": true, "i64": true,
	"int": true, "uint": true, "ptr": true, "uptr": true,
	"byte": true, "rune": true,
	"f8e4m3": true, "f8e5m2": true, "f16": true, "bf16": true, "f32": true, "f64": true,
	"Bool": true, "String": true, "string": true,
	"type": true, "any": true, "never": true,
}

// contextualKeywords lists Oak contextual, proof, protocol, and module keywords
// that tokenize as IDENT in the scanner but must be highlighted as keywords.
var contextualKeywords = map[string]bool{
	"theorem":  true,
	"protocol": true,
	"forall":   true,
	"exists":   true,
	"tag":      true,
	"literals": true,
	"kernel":   true,
	"effects":  true,
	"forbids":  true,
	"laws":     true,
	"dispatch": true,
	"measured": true,
	"where":    true,
	"in":       true,
	"try":      true,
	"return":   true,
	"operator": true,
	"opaque":   true,
	"open":     true,
	"order":    true,
	"module":   true,
	"derive":   true,
}

// isIdentStartRune reports whether r may begin an Oak identifier.
func isIdentStartRune(r rune) bool {
	return r == '_' || unicode.IsLetter(r)
}

// isIdentContinueRune reports whether r may appear inside an Oak identifier.
func isIdentContinueRune(r rune) bool {
	return r == '_' || unicode.IsLetter(r) || unicode.IsDigit(r)
}

// comparePos orders two LSP positions: -1 if a < b, 0 if equal, +1 if a > b.
func comparePos(a, b lsp.Position) int {
	if a.Line != b.Line {
		if a.Line < b.Line {
			return -1
		}
		return 1
	}
	if a.Character != b.Character {
		if a.Character < b.Character {
			return -1
		}
		return 1
	}
	return 0
}

// sameTokenPos reports whether two tokens start at the same line and column.
func sameTokenPos(a, b token.Token) bool {
	return a.Line > 0 && a.Line == b.Line && a.Column == b.Column
}

// isInsideCommentOrString reports whether position lies inside a comment or
// string literal (including unterminated comments or strings while typing).
func isInsideCommentOrString(text string, position lsp.Position) bool {
	sc := scanner.New(text)
	for {
		tok := sc.NextToken()
		if tok.TokenKind == token.EOF {
			break
		}
		if tok.TokenKind == token.TRIVIA {
			continue
		}
		start := lsp.Position{Line: tok.Line - 1, Character: tok.Column - 1}
		end := endTokenPosition(tok)
		switch tok.TokenKind {
		case token.COMMENT:
			isLineComment := tok.ByteStart+1 < len(text) && text[tok.ByteStart] == '/' && text[tok.ByteStart+1] == '/'
			if isLineComment {
				if comparePos(position, start) > 0 && comparePos(position, end) <= 0 {
					return true
				}
			} else {
				if comparePos(position, start) > 0 && comparePos(position, end) < 0 {
					return true
				}
			}
		case token.STRING:
			if comparePos(position, start) > 0 && comparePos(position, end) < 0 {
				return true
			}
		case token.ILLEGAL:
			if strings.HasPrefix(tok.Literal, "unclosed string literal") || tok.Literal == "unterminated block comment" {
				if comparePos(position, start) > 0 && comparePos(position, end) <= 0 {
					return true
				}
			} else if strings.HasPrefix(tok.Literal, "invalid escape sequence in string literal") {
				if comparePos(position, start) > 0 && comparePos(position, end) < 0 {
					return true
				}
			}
		}
	}
	return false
}

// endTokenPosition computes a 0-based end position for a token safely.
func endTokenPosition(tok token.Token) lsp.Position {
	endLine := tok.EndLine
	if endLine <= 0 {
		endLine = tok.Line
	}
	endCol := tok.EndColumn
	if endCol <= 0 {
		endCol = tok.Column + lsp.UTF8ToUTF16Offset(tok.Literal, len(tok.Literal))
	}
	return lsp.Position{Line: endLine - 1, Character: endCol - 1}
}

// expandRange returns the smallest range enclosing both outer and inner.
func expandRange(outer, inner lsp.Range) lsp.Range {
	if inner.Start.Line < 0 {
		return outer
	}
	if outer.Start.Line < 0 {
		return inner
	}
	res := outer
	if comparePos(inner.Start, res.Start) < 0 {
		res.Start = inner.Start
	}
	if comparePos(inner.End, res.End) > 0 {
		res.End = inner.End
	}
	return res
}

// truncateRunes truncates text to at most limit runes without splitting UTF-8.
func truncateRunes(text string, limit int) string {
	if limit <= 0 {
		return ""
	}
	count := 0
	for i := range text {
		if count == limit {
			return text[:i] + "…"
		}
		count++
	}
	return text
}

// docCommentBefore extracts the contiguous block of `//` comment lines
// immediately preceding the 1-based declaration line declLine.
func docCommentBefore(text string, declLine int) string {
	if declLine <= 1 || text == "" {
		return ""
	}
	lines := strings.Split(text, "\n")
	idx := declLine - 2 // 0-based line immediately above declLine
	if idx >= len(lines) {
		idx = len(lines) - 1
	}
	var collected []string
	for idx >= 0 {
		trimmed := strings.TrimSpace(strings.TrimSuffix(lines[idx], "\r"))
		if !strings.HasPrefix(trimmed, "//") {
			break
		}
		body := strings.TrimPrefix(trimmed, "//")
		body = strings.TrimPrefix(body, " ")
		collected = append(collected, body)
		idx--
	}
	if len(collected) == 0 {
		return ""
	}
	for i, j := 0, len(collected)-1; i < j; i, j = i+1, j-1 {
		collected[i], collected[j] = collected[j], collected[i]
	}
	return strings.TrimSpace(strings.Join(collected, "\n"))
}

// bestModel returns the current model when available, otherwise the last-good
// checked model for dir so hover/definition/signatureHelp remain typed mid-edit.
func (s *Server) bestModel(dir string) *compiler.SemanticModel {
	if model := s.modelFor(dir); model != nil {
		return model
	}
	return s.checkedModel(dir)
}

func (s *Server) checkedModelForFile(path string) *compiler.SemanticModel {
	s.mu.Lock()
	defer s.mu.Unlock()
	if m := s.fileChecked[path]; m != nil {
		return m
	}
	return s.checked[filepath.Dir(path)]
}

func (s *Server) bestModelForFile(path string) *compiler.SemanticModel {
	if model := s.modelForFile(path); model != nil {
		return model
	}
	return s.checkedModelForFile(path)
}

// readRegularSourceFile reads a regular .oak file bounded by maxIntellisenseSourceBytes.
func readRegularSourceFile(path string) (string, bool) {
	info, err := os.Stat(path)
	if err != nil || !info.Mode().IsRegular() || info.Size() > maxIntellisenseSourceBytes {
		return "", false
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return "", false
	}
	return string(data), true
}

// findManifestUp walks up from startDir looking for oak.mod.
func findManifestUp(startDir string) (string, modules.Manifest, bool) {
	dir, err := filepath.Abs(startDir)
	if err != nil {
		return "", modules.Manifest{}, false
	}
	for {
		candidate := filepath.Join(dir, modules.ManifestFile)
		info, err := os.Stat(candidate)
		if err == nil && info.Mode().IsRegular() && info.Size() <= modules.MaxManifestSize {
			data, err := os.ReadFile(candidate)
			if err == nil {
				manifest, err := modules.ParseManifest(string(data))
				if err == nil {
					return dir, manifest, true
				}
			}
			return "", modules.Manifest{}, false
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", modules.Manifest{}, false
		}
		dir = parent
	}
}

// resolveStdlibReplacement follows `replace io => iosim` directives in oak.mod.
func resolveStdlibReplacement(fromDir, importPath string) string {
	_, manifest, ok := findManifestUp(fromDir)
	if !ok {
		return importPath
	}
	if target, replaced := manifest.Replaces[importPath]; replaced && modules.StandardLibraryRealization(target) {
		if _, isStd := stdlib.Packages[target]; isStd {
			return target
		}
	}
	return importPath
}

// resolveImportPackageDir maps an import path to its local directory on disk
// using oak.mod (root module, vendor/, replace directives, and $OAKMODCACHE).
func resolveImportPackageDir(fromDir, importPath string) (string, bool) {
	if importPath == "" {
		return "", false
	}
	modRoot, manifest, ok := findManifestUp(fromDir)
	if !ok {
		return "", false
	}

	type candidateRoot struct {
		prefix string
		dir    string
	}
	var candidates []candidateRoot

	if manifest.Path != "" && modules.HasPathPrefix(importPath, manifest.Path) {
		candidates = append(candidates, candidateRoot{prefix: manifest.Path, dir: modRoot})
	}
	// Vendor copies take precedence over replace directives and module cache.
	for _, req := range manifest.Requires {
		if !modules.HasPathPrefix(importPath, req.Path) {
			continue
		}
		vendored := filepath.Join(modRoot, modules.VendorDir, filepath.FromSlash(req.Path))
		if info, err := os.Stat(vendored); err == nil && info.IsDir() {
			candidates = append(candidates, candidateRoot{prefix: req.Path, dir: vendored})
			continue
		}
		if rep, replaced := manifest.Replaces[req.Path]; replaced && !modules.StandardLibraryRealization(rep) {
			repDir := rep
			if !filepath.IsAbs(repDir) {
				repDir = filepath.Join(modRoot, filepath.FromSlash(repDir))
			}
			candidates = append(candidates, candidateRoot{prefix: req.Path, dir: repDir})
			continue
		}
		if cache := os.Getenv("OAKMODCACHE"); cache != "" {
			cacheDir := filepath.Join(cache, filepath.FromSlash(req.Path)+"@v"+req.Version.String())
			if info, err := os.Stat(cacheDir); err == nil && info.IsDir() {
				candidates = append(candidates, candidateRoot{prefix: req.Path, dir: cacheDir})
			}
		}
	}
	// Also check replace entries directly in case manifest has a local replace.
	for repPath, target := range manifest.Replaces {
		if modules.StandardLibraryRealization(target) || !modules.HasPathPrefix(importPath, repPath) {
			continue
		}
		repDir := target
		if !filepath.IsAbs(repDir) {
			repDir = filepath.Join(modRoot, filepath.FromSlash(repDir))
		}
		candidates = append(candidates, candidateRoot{prefix: repPath, dir: repDir})
	}
	if len(candidates) == 0 {
		return "", false
	}
	sort.SliceStable(candidates, func(i, j int) bool {
		return len(candidates[i].prefix) > len(candidates[j].prefix)
	})
	for _, cand := range candidates {
		rel := strings.TrimPrefix(strings.TrimPrefix(importPath, cand.prefix), "/")
		dir := cand.dir
		if rel != "" {
			dir = filepath.Join(cand.dir, filepath.FromSlash(rel))
		}
		info, err := os.Stat(dir)
		if err != nil || !info.IsDir() {
			continue
		}
		rootReal, errRoot := filepath.EvalSymlinks(cand.dir)
		dirReal, errDir := filepath.EvalSymlinks(dir)
		if errRoot == nil && errDir == nil {
			relCheck, errRel := filepath.Rel(rootReal, dirReal)
			if errRel != nil || relCheck == ".." || strings.HasPrefix(relCheck, ".."+string(filepath.Separator)) {
				continue
			}
		}
		absDir, err := filepath.Abs(dir)
		if err == nil {
			return absDir, true
		}
		return dir, true
	}
	return "", false
}

// resolveImportSources returns the parsed source files of an imported package
// (from workspace disk with open editor overlays, or from embedded stdlib).
func (s *Server) resolveImportSources(fromDir, importPath string) ([]packageSourceFile, bool) {
	if importPath == "" {
		return nil, false
	}
	if dir, ok := resolveImportPackageDir(fromDir, importPath); ok {
		entries, err := os.ReadDir(dir)
		if err != nil {
			return nil, false
		}
		var names []string
		for _, entry := range entries {
			name := entry.Name()
			if entry.IsDir() || !strings.HasSuffix(name, ".oak") || strings.HasPrefix(name, ".") || strings.HasSuffix(name, "_test.oak") {
				continue
			}
			names = append(names, name)
		}
		sort.Strings(names)
		sources := make([]packageSourceFile, 0, len(names))
		for _, name := range names {
			filePath := filepath.Join(dir, name)
			text, ok := s.document(filePath)
			if !ok {
				text, ok = readRegularSourceFile(filePath)
				if !ok {
					continue
				}
			}
			prog := parseProgram(text)
			sources = append(sources, packageSourceFile{Path: filePath, Text: text, Program: prog})
		}
		if len(sources) > 0 {
			return sources, false
		}
	}

	resolvedStd := resolveStdlibReplacement(fromDir, importPath)
	if text, ok := stdlib.Packages[resolvedStd]; ok {
		prog := parsedStdlibProgram(resolvedStd, text)
		return []packageSourceFile{{Path: "<stdlib>/" + resolvedStd + ".oak", Text: text, Program: prog}}, true
	}
	return nil, false
}

// packageSourceFiles returns all .oak source files in the same package
// directory as path, with path first and open editor overlays preferred.
func (s *Server) packageSourceFiles(path, text string, program *ast.Program) []packageSourceFile {
	var files []packageSourceFile
	if program == nil && text != "" {
		program = parseProgram(text)
	}
	files = append(files, packageSourceFile{Path: path, Text: text, Program: program})
	dir := filepath.Dir(path)
	entries, err := os.ReadDir(dir)
	if err != nil {
		return files
	}
	var names []string
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".oak") || strings.HasPrefix(name, ".") {
			continue
		}
		other := filepath.Join(dir, name)
		if sameFilePath(other, path) {
			continue
		}
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		other := filepath.Join(dir, name)
		otherText, ok := s.document(other)
		if !ok {
			otherText, ok = readRegularSourceFile(other)
			if !ok {
				continue
			}
		}
		prog := parseProgram(otherText)
		files = append(files, packageSourceFile{Path: other, Text: otherText, Program: prog})
	}
	return files
}

// importsMap maps each import alias in program to its ImportStatement.
func importsMap(program *ast.Program) map[string]*ast.ImportStatement {
	out := map[string]*ast.ImportStatement{}
	if program == nil {
		return out
	}
	for _, stmt := range program.Statements {
		imp, ok := stmt.(*ast.ImportStatement)
		if !ok || imp.Path == nil || imp.Open || len(imp.Names) > 0 {
			continue
		}
		alias := modules.LastSegment(imp.Path.Value)
		if imp.Alias != nil {
			alias = imp.Alias.Value
		}
		out[alias] = imp
	}
	return out
}

// selectiveImportsMap maps each selectively imported symbol name to its import path.
func selectiveImportsMap(program *ast.Program) map[string]string {
	out := map[string]string{}
	if program == nil {
		return out
	}
	for _, stmt := range program.Statements {
		imp, ok := stmt.(*ast.ImportStatement)
		if !ok || imp.Path == nil || len(imp.Names) == 0 {
			continue
		}
		for _, n := range imp.Names {
			if n != nil {
				out[n.Value] = imp.Path.Value
			}
		}
	}
	return out
}

// openImportsList lists import paths brought in via `open import(...)`.
func openImportsList(program *ast.Program) []string {
	var out []string
	if program == nil {
		return out
	}
	for _, stmt := range program.Statements {
		imp, ok := stmt.(*ast.ImportStatement)
		if ok && imp.Open && imp.Path != nil {
			out = append(out, imp.Path.Value)
		}
	}
	return out
}

// semanticContextForFile recovers the SemanticContext stamp the compiler placed
// on tokens originating from path in model.Tree.Root.
func semanticContextForFile(model *compiler.SemanticModel, path string) string {
	if model == nil || model.Tree == nil {
		return ""
	}
	if model.Tree.Root != nil {
		for _, stmt := range model.Tree.Root.Statements {
			tok, ok := statementPrimaryToken(stmt)
			if !ok || tok.SemanticContext == "" {
				continue
			}
			pkg, file := tok.Origin()
			if file != "" && sameFilePath(file, path) {
				if pkg != "" {
					return pkg + "#" + file
				}
				return file
			}
		}
	}
	if model.Tree.Modules != nil && model.Tree.Modules.RootPackage != "" {
		return model.Tree.Modules.RootPackage + "#" + path
	}
	return ""
}

func statementPrimaryToken(stmt ast.Statement) (token.Token, bool) {
	switch s := stmt.(type) {
	case *ast.FunctionStatement:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	case *ast.VariableDeclaration:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	case *ast.ADTType:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	case *ast.InterfaceType:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	case *ast.ProtocolDeclaration:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	case *ast.TagDeclaration:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	case *ast.ModuleDeclaration:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	case *ast.LiteralsDeclaration:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	case *ast.ConcurrentDeclaration:
		if s.Name != nil {
			return s.Name.Token, true
		}
		return s.Token, true
	}
	return token.Token{}, false
}

// expressionTypeAtToken looks up the checked expression type recorded for tok
// in model, stamping tok with path's SemanticContext first.
func expressionTypeAtToken(model *compiler.SemanticModel, path string, tok token.Token) (typechecker.Type, bool) {
	if model == nil || model.TypeChecker == nil {
		return nil, false
	}
	if ctx := semanticContextForFile(model, path); ctx != "" {
		stamped := tok
		stamped.SemanticContext = ctx
		if typ, ok := model.TypeChecker.ExpressionTypeAt(stamped); ok && typ != nil {
			return typ, true
		}
	}
	if typ, ok := model.TypeChecker.ExpressionTypeAt(tok); ok && typ != nil {
		return typ, true
	}
	return nil, false
}

// formatCheckedType formats a checked typechecker.Type cleanly with demangled
// package paths and source-spelled generic instantiations.
func formatCheckedType(tc *typechecker.TypeChecker, typ typechecker.Type) string {
	if typ == nil {
		return ""
	}
	switch t := typ.(type) {
	case *typechecker.FunctionType:
		params := make([]string, len(t.Parameters))
		for i, p := range t.Parameters {
			params[i] = formatCheckedType(tc, p)
		}
		ret := formatCheckedType(tc, t.ReturnType)
		if ret == "" {
			ret = "()"
		}
		return fmt.Sprintf("fn(%s) -> %s", strings.Join(params, ", "), ret)
	case *typechecker.RecordType:
		if t.Name != "" {
			name := t.Name
			if tc != nil {
				name = tc.SourceSpellingOfName(name)
			}
			return modules.DemangleText(name)
		}
		if len(t.Fields) == 0 {
			return "struct{}"
		}
		order := t.Order
		if len(order) != len(t.Fields) {
			order = make([]string, 0, len(t.Fields))
			for k := range t.Fields {
				order = append(order, k)
			}
			sort.Strings(order)
		}
		parts := make([]string, 0, len(order))
		for _, k := range order {
			parts = append(parts, fmt.Sprintf("%s: %s", k, formatCheckedType(tc, t.Fields[k])))
		}
		return "struct { " + strings.Join(parts, ", ") + " }"
	case *typechecker.NarrowedADTVariantType:
		parent := t.ADTName
		if tc != nil {
			parent = tc.SourceSpellingOfName(parent)
		}
		if len(t.TypeArgs) > 0 {
			args := make([]string, len(t.TypeArgs))
			for i, a := range t.TypeArgs {
				args[i] = formatCheckedType(tc, a)
			}
			parent = fmt.Sprintf("%s[%s]", parent, strings.Join(args, ", "))
		}
		return modules.DemangleText(parent) + "::" + t.VariantName
	}
	if tc != nil {
		return modules.DemangleText(tc.SourceSpelling(typ))
	}
	return modules.DemangleText(typ.String())
}

// walkAllDeclarations visits every VariableDeclaration nested inside expr.
func walkAllDeclarations(expr ast.Expression, visit func(*ast.VariableDeclaration)) {
	var walkStmt func(ast.Statement)
	var walkExpr func(ast.Expression)

	walkStmt = func(stmt ast.Statement) {
		if stmt == nil {
			return
		}
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			visit(s)
			walkExpr(s.Value)
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				walkStmt(inner)
			}
		case *ast.WhileStatement:
			walkExpr(s.Condition)
			if s.Body != nil {
				walkStmt(s.Body)
			}
		case *ast.IfStatement:
			walkExpr(s.Condition)
			if s.Consequence != nil {
				walkStmt(s.Consequence)
			}
			if s.Alternative != nil {
				walkStmt(s.Alternative)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				walkStmt(s.Body)
			}
		case *ast.DeferStatement:
			walkStmt(s.Body)
		case *ast.ReturnStatement:
			walkExpr(s.Value)
		case *ast.AssignmentStatement:
			walkExpr(s.Value)
		case *ast.IndexAssignmentStatement:
			walkExpr(s.Value)
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		}
	}

	walkExpr = func(expr ast.Expression) {
		if expr == nil {
			return
		}
		switch e := expr.(type) {
		case *ast.BlockExpression:
			if e.Block != nil {
				walkStmt(e.Block)
			}
		case *ast.MatchExpression:
			walkExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm != nil {
					walkExpr(arm.Body)
				}
			}
		case *ast.FunctionLiteral:
			if e.Body != nil {
				walkStmt(e.Body)
			}
		case *ast.InvocationExpression:
			walkExpr(e.Function)
			for _, arg := range e.Arguments {
				walkExpr(arg)
			}
		case *ast.InfixExpression:
			walkExpr(e.Left)
			walkExpr(e.Right)
		case *ast.PrefixExpression:
			walkExpr(e.Right)
		case *ast.TryExpression:
			walkExpr(e.Operand)
		}
	}

	walkExpr(expr)
}

// walkPatternBindings visits every identifier bound inside match arm patterns
// under expr, together with the enclosing MatchExpression and VariantPattern (if any).
func walkPatternBindings(expr ast.Expression, visit func(ident *ast.Identifier, variant *ast.VariantPattern, match *ast.MatchExpression)) {
	var walkPat func(ast.Pattern, *ast.VariantPattern, *ast.MatchExpression)
	var walkStmt func(ast.Statement)
	var walkExpr func(ast.Expression)

	walkPat = func(pat ast.Pattern, parentVariant *ast.VariantPattern, match *ast.MatchExpression) {
		if pat == nil {
			return
		}
		switch p := pat.(type) {
		case *ast.BindingPattern:
			if p.Name != nil && p.Name.Value != "_" {
				visit(p.Name, parentVariant, match)
			}
		case *ast.VariantPattern:
			if p.Payload != nil {
				walkPat(p.Payload, p, match)
			}
		}
	}

	walkStmt = func(stmt ast.Statement) {
		if stmt == nil {
			return
		}
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			walkExpr(s.Value)
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				walkStmt(inner)
			}
		case *ast.WhileStatement:
			walkExpr(s.Condition)
			if s.Body != nil {
				walkStmt(s.Body)
			}
		case *ast.IfStatement:
			walkExpr(s.Condition)
			if s.Consequence != nil {
				walkStmt(s.Consequence)
			}
			if s.Alternative != nil {
				walkStmt(s.Alternative)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				walkStmt(s.Body)
			}
		case *ast.DeferStatement:
			walkStmt(s.Body)
		case *ast.ReturnStatement:
			walkExpr(s.Value)
		case *ast.AssignmentStatement:
			walkExpr(s.Value)
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		}
	}

	walkExpr = func(expr ast.Expression) {
		if expr == nil {
			return
		}
		switch e := expr.(type) {
		case *ast.BlockExpression:
			if e.Block != nil {
				walkStmt(e.Block)
			}
		case *ast.MatchExpression:
			walkExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm != nil {
					walkPat(arm.Pattern, nil, e)
					walkExpr(arm.Body)
				}
			}
		case *ast.FunctionLiteral:
			if e.Body != nil {
				walkStmt(e.Body)
			}
		case *ast.InvocationExpression:
			walkExpr(e.Function)
			for _, arg := range e.Arguments {
				walkExpr(arg)
			}
		case *ast.InfixExpression:
			walkExpr(e.Left)
			walkExpr(e.Right)
		case *ast.PrefixExpression:
			walkExpr(e.Right)
		case *ast.TryExpression:
			walkExpr(e.Operand)
		}
	}

	walkExpr(expr)
}

// enclosingFunction returns the FunctionStatement enclosing 1-based line1.
// When a mid-edit syntax error prevented the parser from recording EndToken,
// the function's span extends to the line before the next top-level statement.
func enclosingFunction(program *ast.Program, line1 int) *ast.FunctionStatement {
	if program == nil {
		return nil
	}
	for i, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok {
			continue
		}
		start := fn.Token.Line
		if fn.Name != nil && fn.Name.Token.Line > 0 && (start == 0 || fn.Name.Token.Line < start) {
			start = fn.Name.Token.Line
		}
		if start == 0 || line1 < start {
			continue
		}
		end := fn.EndToken.Line
		if end == 0 {
			end = 1 << 30
			for j := i + 1; j < len(program.Statements); j++ {
				if nextTok, hasTok := statementPrimaryToken(program.Statements[j]); hasTok && nextTok.Line > start {
					end = nextTok.Line - 1
					break
				}
			}
		}
		if start <= line1 && line1 <= end {
			return fn
		}
	}
	return nil
}

// enclosingMatchScrutineeType finds the checked type of the MatchExpression
// scrutinee whose arm contains a variant pattern at dotTok.
func enclosingMatchScrutineeType(program *ast.Program, model *compiler.SemanticModel, path string, dotTok token.Token) typechecker.Type {
	if program == nil || model == nil || model.TypeChecker == nil {
		return nil
	}
	fn := enclosingFunction(program, dotTok.Line)
	if fn == nil {
		return nil
	}
	var matchNode *ast.MatchExpression
	var walkStmt func(ast.Statement)
	var walkExpr func(ast.Expression)
	walkStmt = func(stmt ast.Statement) {
		if stmt == nil || matchNode != nil {
			return
		}
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			walkExpr(s.Value)
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				walkStmt(inner)
			}
		case *ast.WhileStatement:
			walkExpr(s.Condition)
			if s.Body != nil {
				walkStmt(s.Body)
			}
		case *ast.IfStatement:
			walkExpr(s.Condition)
			if s.Consequence != nil {
				walkStmt(s.Consequence)
			}
			if s.Alternative != nil {
				walkStmt(s.Alternative)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				walkStmt(s.Body)
			}
		case *ast.DeferStatement:
			walkStmt(s.Body)
		case *ast.ReturnStatement:
			walkExpr(s.Value)
		case *ast.AssignmentStatement:
			walkExpr(s.Value)
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		}
	}
	walkExpr = func(expr ast.Expression) {
		if expr == nil || matchNode != nil {
			return
		}
		switch e := expr.(type) {
		case *ast.BlockExpression:
			if e.Block != nil {
				walkStmt(e.Block)
			}
		case *ast.MatchExpression:
			var matchesPat func(ast.Pattern) bool
			matchesPat = func(pat ast.Pattern) bool {
				vp, ok := pat.(*ast.VariantPattern)
				if !ok || vp == nil {
					return false
				}
				if sameTokenPos(vp.Token, dotTok) || (vp.Variant != nil && vp.Variant.Token.Line == dotTok.Line && vp.Variant.Token.Column == dotTok.Column+1) {
					return true
				}
				return matchesPat(vp.Payload)
			}
			for _, arm := range e.Arms {
				if arm == nil {
					continue
				}
				if matchesPat(arm.Pattern) {
					matchNode = e
					return
				}
				walkExpr(arm.Body)
			}
		case *ast.FunctionLiteral:
			if e.Body != nil {
				walkStmt(e.Body)
			}
		case *ast.InvocationExpression:
			walkExpr(e.Function)
			for _, arg := range e.Arguments {
				walkExpr(arg)
			}
		case *ast.InfixExpression:
			walkExpr(e.Left)
			walkExpr(e.Right)
		case *ast.PrefixExpression:
			walkExpr(e.Right)
		case *ast.TryExpression:
			walkExpr(e.Operand)
		}
	}
	walkExpr(fn.Body)
	if matchNode == nil || matchNode.Scrutinee == nil {
		return nil
	}
	if scrTok, ok := ast.ExpressionToken(matchNode.Scrutinee); ok {
		if typ, found := expressionTypeAtToken(model, path, scrTok); found {
			return typ
		}
	}
	return nil
}

// checkedLocalType looks up the type the checker inferred for a local
// VariableDeclaration inside fn via CheckedDeclarationType.
func checkedLocalType(model *compiler.SemanticModel, path string, fn *ast.FunctionStatement, name string, line1 int) typechecker.Type {
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil || fn == nil || fn.Name == nil {
		return nil
	}
	var best typechecker.Type
	bestDist := 1 << 30
	for _, stmt := range model.Tree.Root.Statements {
		checkedFn, ok := stmt.(*ast.FunctionStatement)
		if !ok || checkedFn.Name == nil || checkedFn.Name.Value != fn.Name.Value {
			continue
		}
		if _, file := checkedFn.Name.Token.Origin(); file != "" && !sameFilePath(file, path) {
			continue
		}
		walkAllDeclarations(checkedFn.Body, func(decl *ast.VariableDeclaration) {
			if decl == nil || decl.Name == nil || decl.Name.Value != name {
				return
			}
			typ := model.TypeChecker.Env().CheckedDeclarationType(decl)
			if typ == nil {
				return
			}
			dist := decl.Name.Token.Line - line1
			if dist < 0 {
				dist = -dist
			}
			if best == nil || dist < bestDist {
				best = typ
				bestDist = dist
			}
		})
	}
	return best
}

// formatASTParams renders a parameter list from AST nodes safely.
func formatASTParams(params []*ast.FunctionParameter) string {
	parts := make([]string, 0, len(params))
	for _, p := range params {
		if p == nil || p.Name == nil {
			continue
		}
		if p.Type != nil {
			parts = append(parts, p.Name.Value+": "+p.Type.String())
		} else {
			parts = append(parts, p.Name.Value)
		}
	}
	return strings.Join(parts, ", ")
}

// formatTheoremSignature renders `theorem <name>(...): Bool`.
func formatTheoremSignature(fn *ast.FunctionStatement) string {
	if fn == nil || fn.Name == nil {
		return ""
	}
	return fmt.Sprintf("theorem %s(%s): Bool", fn.Name.Value, formatASTParams(fn.Parameters))
}

// formatASTFunctionSignature renders a function or theorem declaration signature.
func formatASTFunctionSignature(fn *ast.FunctionStatement) string {
	if fn == nil || fn.Name == nil {
		return ""
	}
	if fn.Theorem {
		return formatTheoremSignature(fn)
	}
	typeParams := ""
	if len(fn.TypeParams) > 0 {
		tps := make([]string, 0, len(fn.TypeParams))
		for _, tp := range fn.TypeParams {
			if tp != nil && tp.Name != nil {
				tps = append(tps, tp.String())
			}
		}
		if len(tps) > 0 {
			typeParams = "[" + strings.Join(tps, ", ") + "]"
		}
	}
	ret := ""
	if fn.ReturnType != nil {
		ret = ": " + fn.ReturnType.String()
	}
	return fmt.Sprintf("%s%s: (%s)%s", fn.Name.Value, typeParams, formatASTParams(fn.Parameters), ret)
}

// formatASTDeclaration renders a top-level AST declaration safely (never
// panicking when VariableDeclaration.Value is nil).
func formatASTDeclaration(stmt ast.Statement) (name, sig string, line int, ok bool) {
	switch d := stmt.(type) {
	case *ast.FunctionStatement:
		if d.Name == nil {
			return "", "", 0, false
		}
		return d.Name.Value, formatASTFunctionSignature(d), d.Name.Token.Line, true
	case *ast.VariableDeclaration:
		if d.Name == nil {
			return "", "", 0, false
		}
		if d.Type != nil {
			return d.Name.Value, fmt.Sprintf("%s: %s", d.Name.Value, d.Type.String()), d.Name.Token.Line, true
		}
		if d.Value == nil {
			return d.Name.Value, d.Name.Value, d.Name.Token.Line, true
		}
		return d.Name.Value, fmt.Sprintf("%s := %s", d.Name.Value, truncateRunes(d.Value.String(), 60)), d.Name.Token.Line, true
	case *ast.ADTType:
		if d.Name == nil {
			return "", "", 0, false
		}
		return d.Name.Value, formatADTHeader(d), d.Name.Token.Line, true
	case *ast.InterfaceType:
		if d.Name == nil {
			return "", "", 0, false
		}
		return d.Name.Value, d.Name.Value + ": interface", d.Name.Token.Line, true
	case *ast.ProtocolDeclaration:
		if d.Name == nil {
			return "", "", 0, false
		}
		return d.Name.Value, "protocol " + d.Name.Value, d.Name.Token.Line, true
	case *ast.TagDeclaration:
		if d.Name == nil {
			return "", "", 0, false
		}
		return d.Name.Value, d.String(), d.Name.Token.Line, true
	case *ast.LiteralsDeclaration:
		if d.Name == nil {
			return "", "", 0, false
		}
		return d.Name.Value, d.Name.Value + ": literals", d.Name.Token.Line, true
	case *ast.ModuleDeclaration:
		if d.Name == nil {
			return "", "", 0, false
		}
		return d.Name.Value, "module " + d.Name.Value, d.Name.Token.Line, true
	}
	return "", "", 0, false
}

// formatADTHeader formats a struct or sum ADT declaration concisely.
func formatADTHeader(adt *ast.ADTType) string {
	if adt == nil || adt.Name == nil {
		return ""
	}
	prefix := adt.Name.Value
	if len(adt.TypeParams) > 0 {
		tps := make([]string, 0, len(adt.TypeParams))
		for _, tp := range adt.TypeParams {
			if tp != nil && tp.Name != nil {
				tps = append(tps, tp.String())
			}
		}
		if len(tps) > 0 {
			prefix += "[" + strings.Join(tps, ", ") + "]"
		}
	}
	if rec := recordOf(adt); rec != nil {
		fields := make([]string, 0, len(rec.FieldOrder))
		for _, f := range rec.FieldOrder {
			if f.Value != nil {
				fields = append(fields, fmt.Sprintf("%s: %s", f.Name, f.Value.String()))
			} else {
				fields = append(fields, f.Name)
			}
		}
		if len(fields) == 0 {
			return prefix + ": type = struct {}"
		}
		return fmt.Sprintf("%s: type = struct { %s }", prefix, strings.Join(fields, ", "))
	}
	if len(adt.Variants) > 0 {
		variants := make([]string, 0, len(adt.Variants))
		for _, v := range adt.Variants {
			if v == nil || v.Name == nil {
				continue
			}
			variant := v.Name.Value
			if v.Payload != nil {
				variant = fmt.Sprintf("%s: %s", v.Name.Value, v.Payload.String())
			}
			// The result of an indexed constructor is part of what the
			// declaration says: which instances have the variant
			// (docs/spec/30-adts-patterns.md section 9).
			if v.Result != nil {
				variant += " => " + v.Result.String()
			}
			variants = append(variants, variant)
		}
		if len(variants) > 0 {
			return fmt.Sprintf("%s: type = %s", prefix, strings.Join(variants, " | "))
		}
	}
	return prefix + ": type"
}

// formatHoverResult builds an LSP Hover object with optional doc comment.
func formatHoverResult(sig, doc string, tok token.Token) map[string]interface{} {
	if sig == "" {
		return nil
	}
	value := "```oak\n" + sig + "\n```"
	if doc != "" {
		value += "\n\n" + doc
	}
	return map[string]interface{}{
		"contents": map[string]string{"kind": "markdown", "value": value},
		"range":    wireRng(tokenRange(tok)),
	}
}

// splitTypeOwner splits a mangled or qualified type name into (pkgPath, shortName).
func splitTypeOwner(raw string, impMap map[string]*ast.ImportStatement) (pkgPath, typeName string) {
	raw = strings.TrimSpace(raw)
	if raw == "" {
		return "", ""
	}
	// Strip generic arguments e.g. Box[i32] -> Box.
	if idx := strings.IndexByte(raw, '['); idx >= 0 {
		raw = raw[:idx]
	}
	if p, n, ok := modules.Demangle(raw); ok {
		return p, n
	}
	if dot := strings.LastIndexByte(raw, '.'); dot >= 0 {
		left := raw[:dot]
		right := raw[dot+1:]
		if imp, ok := impMap[left]; ok && imp.Path != nil {
			return imp.Path.Value, right
		}
		return left, right
	}
	return "", raw
}

// findDeclarationInSources locates a top-level declaration named name in sources.
func findDeclarationInSources(sources []packageSourceFile, name string, exportedOnly bool) (ast.Statement, packageSourceFile, token.Token, bool) {
	for _, src := range sources {
		if src.Program == nil {
			continue
		}
		for _, stmt := range src.Program.Statements {
			switch d := stmt.(type) {
			case *ast.FunctionStatement:
				if d.Name != nil && d.Receiver == nil && d.Name.Value == name && (!exportedOnly || d.Exported) {
					return d, src, d.Name.Token, true
				}
			case *ast.VariableDeclaration:
				if d.Name != nil && d.Name.Value == name && (!exportedOnly || d.Exported) {
					return d, src, d.Name.Token, true
				}
			case *ast.ADTType:
				if d.Name != nil && d.Name.Value == name && (!exportedOnly || d.Exported) {
					return d, src, d.Name.Token, true
				}
			case *ast.InterfaceType:
				if d.Name != nil && d.Name.Value == name && (!exportedOnly || d.Exported) {
					return d, src, d.Name.Token, true
				}
			case *ast.ProtocolDeclaration:
				if d.Name != nil && d.Name.Value == name && (!exportedOnly || d.Exported) {
					return d, src, d.Name.Token, true
				}
			case *ast.TagDeclaration:
				if d.Name != nil && d.Name.Value == name && (!exportedOnly || d.Exported) {
					return d, src, d.Name.Token, true
				}
			case *ast.LiteralsDeclaration:
				if d.Name != nil && d.Name.Value == name && (!exportedOnly || d.Exported) {
					return d, src, d.Name.Token, true
				}
			case *ast.ModuleDeclaration:
				if d.Name != nil && d.Name.Value == name {
					return d, src, d.Name.Token, true
				}
			}
		}
	}
	return nil, packageSourceFile{}, token.Token{}, false
}

// findMethodInSources locates a receiver method `name` on `typeName`.
func findMethodInSources(sources []packageSourceFile, typeName, name string) (*ast.FunctionStatement, packageSourceFile, bool) {
	for _, src := range sources {
		if src.Program == nil {
			continue
		}
		for _, stmt := range src.Program.Statements {
			fn, ok := stmt.(*ast.FunctionStatement)
			if !ok || fn.Name == nil || fn.Receiver == nil || fn.Receiver.Type == nil || fn.Name.Value != name {
				continue
			}
			recvType := fn.Receiver.Type.String()
			if idx := strings.IndexByte(recvType, '['); idx >= 0 {
				recvType = recvType[:idx]
			}
			if recvType == typeName {
				return fn, src, true
			}
		}
	}
	return nil, packageSourceFile{}, false
}

// findStructFieldInSources finds field `fieldName` inside struct `typeName`.
func findStructFieldInSources(sources []packageSourceFile, typeName, fieldName string) (ast.RecordField, packageSourceFile, bool) {
	for _, src := range sources {
		if src.Program == nil {
			continue
		}
		for _, stmt := range src.Program.Statements {
			adt, ok := stmt.(*ast.ADTType)
			if !ok || adt.Name == nil {
				continue
			}
			if typeName != "" && adt.Name.Value != typeName {
				continue
			}
			rec := recordOf(adt)
			if rec == nil {
				continue
			}
			for _, f := range rec.FieldOrder {
				if f.Name == fieldName {
					return f, src, true
				}
			}
		}
	}
	return ast.RecordField{}, packageSourceFile{}, false
}

// findVariantInSources finds variant `variantName` inside sum ADT `adtName` (or
// any sum ADT in sources when adtName is empty).
func findVariantInSources(sources []packageSourceFile, adtName, variantName string) (*ast.ADTType, *ast.ADTVariant, packageSourceFile, bool) {
	for _, src := range sources {
		if src.Program == nil {
			continue
		}
		for _, stmt := range src.Program.Statements {
			adt, ok := stmt.(*ast.ADTType)
			if !ok || adt.Name == nil || recordOf(adt) != nil {
				continue
			}
			if adtName != "" && adt.Name.Value != adtName {
				continue
			}
			for _, v := range adt.Variants {
				if v != nil && v.Name != nil && v.Name.Value == variantName {
					return adt, v, src, true
				}
			}
		}
	}
	return nil, nil, packageSourceFile{}, false
}

// isBareVariantDot reports whether the dot at dotIdx in tokens introduces a
// bare variant expression/pattern (e.g. `.Line(3)`, `(.Dot)`, `? .Dot =>`)
// rather than a member/field access on a preceding receiver.
func isBareVariantDot(tokens []token.Token, dotIdx int) bool {
	if dotIdx <= 0 {
		return true
	}
	prev := tokens[dotIdx-1]
	switch prev.TokenKind {
	case token.IDENT, token.RPAREN, token.RBRACK, token.RBRACE, token.INT, token.FLOAT, token.STRING:
		return false
	default:
		return true
	}
}

// resolveReceiverRecordType determines the record/struct type of the receiver
// immediately before the `.` token at dotIdx.
func (s *Server) resolveReceiverRecordType(path, text string, program *ast.Program, model *compiler.SemanticModel, tokens []token.Token, dotIdx int, position lsp.Position) (pkgPath, typeName string, recType *typechecker.RecordType) {
	if dotIdx <= 0 {
		return "", "", nil
	}
	impMap := importsMap(program)
	extractRecord := func(typ typechecker.Type) (string, string, *typechecker.RecordType, bool) {
		if typ == nil {
			return "", "", nil, false
		}
		if rec, ok := typ.(*typechecker.RecordType); ok {
			p, n := splitTypeOwner(rec.Name, impMap)
			if model != nil && model.TypeChecker != nil && rec.Name != "" {
				spelled := model.TypeChecker.SourceSpellingOfName(rec.Name)
				if sp, sn := splitTypeOwner(spelled, impMap); sn != "" {
					p, n = sp, sn
				}
			}
			return p, n, rec, true
		}
		if gen, ok := typ.(*typechecker.GenericType); ok {
			p, n := splitTypeOwner(gen.Name, impMap)
			return p, n, nil, n != ""
		}
		if adt, ok := typ.(*typechecker.ADTType); ok {
			p, n := splitTypeOwner(adt.Name, impMap)
			return p, n, nil, n != ""
		}
		return "", "", nil, false
	}

	prev := tokens[dotIdx-1]
	switch prev.TokenKind {
	case token.IDENT:
		// 1. Direct checked type of the identifier token (e.g. `p` in `p.x`).
		if typ, ok := expressionTypeAtToken(model, path, prev); ok {
			if p, n, rec, found := extractRecord(typ); found {
				return p, n, rec
			}
		}
		// 2. Chained field access `a.b.x`: check previous `.` token's expression type.
		if dotIdx >= 3 && tokens[dotIdx-2].TokenKind == token.DOT {
			if typ, ok := expressionTypeAtToken(model, path, tokens[dotIdx-2]); ok {
				if p, n, rec, found := extractRecord(typ); found {
					return p, n, rec
				}
			}
			// Recursively resolve `a` then look up field `b`.
			outerPkg, outerType, outerRec := s.resolveReceiverRecordType(path, text, program, model, tokens, dotIdx-2, position)
			if outerRec != nil {
				if fieldTyp := outerRec.Fields[prev.Literal]; fieldTyp != nil {
					if p, n, rec, found := extractRecord(fieldTyp); found {
						return p, n, rec
					}
				}
			}
			if outerType != "" {
				var srcs []packageSourceFile
				if outerPkg != "" {
					srcs, _ = s.resolveImportSources(filepath.Dir(path), outerPkg)
				} else {
					srcs = s.packageSourceFiles(path, text, program)
				}
				if field, _, found := findStructFieldInSources(srcs, outerType, prev.Literal); found && field.Value != nil {
					p, n := splitTypeOwner(field.Value.String(), impMap)
					if p == "" {
						p = outerPkg
					}
					return p, n, nil
				}
			}
		}
		// 3. Declared or inferred type of local/parameter/global `prev.Literal`.
		if typ := s.resolveIdentifierType(path, text, program, model, prev.Literal, position); typ != nil {
			if p, n, rec, found := extractRecord(typ); found {
				return p, n, rec
			}
		}
		if raw := declaredTypeName(program, model, prev.Literal, position); raw != "" {
			p, n := splitTypeOwner(raw, impMap)
			var rec *typechecker.RecordType
			if model != nil && model.TypeChecker != nil {
				lookupName := raw
				if p != "" {
					lookupName = modules.Mangle(p, n)
				}
				if scheme, ok := model.TypeChecker.Env().Get(lookupName); ok && scheme != nil {
					rec, _ = scheme.Type.(*typechecker.RecordType)
				}
			}
			return p, n, rec
		}
	case token.RPAREN:
		// Call expression `callee(...).` or parenthesized `(expr).`.
		openIdx := matchingOpenToken(tokens, dotIdx-1, token.LPAREN, token.RPAREN)
		if openIdx < 0 {
			return "", "", nil
		}
		// 1. Checked type of InvocationExpression (whose token is '(').
		if typ, ok := expressionTypeAtToken(model, path, tokens[openIdx]); ok {
			if p, n, rec, found := extractRecord(typ); found {
				return p, n, rec
			}
		}
		// 2. Inspect callee before '(' (skipping optional generic args `[...]`).
		calleeIdx := openIdx - 1
		if calleeIdx >= 0 && tokens[calleeIdx].TokenKind == token.RBRACK {
			if openBrack := matchingOpenToken(tokens, calleeIdx, token.LBRACK, token.RBRACK); openBrack >= 0 {
				calleeIdx = openBrack - 1
			}
		}
		if calleeIdx >= 0 && tokens[calleeIdx].TokenKind == token.IDENT {
			if retTyp, retRawPkg, retRawName := s.resolveCalleeReturnType(path, text, program, model, tokens, calleeIdx, position); retTyp != nil || retRawName != "" {
				if retTyp != nil {
					if p, n, rec, found := extractRecord(retTyp); found {
						return p, n, rec
					}
				}
				return retRawPkg, retRawName, nil
			}
		} else if openIdx+2 == dotIdx-1 && tokens[openIdx+1].TokenKind == token.IDENT {
			// Parenthesized identifier `(p).`
			return s.resolveReceiverRecordType(path, text, program, model, tokens, dotIdx-1, position)
		}
	case token.RBRACK:
		// Indexing expression `arr[i].`
		openIdx := matchingOpenToken(tokens, dotIdx-1, token.LBRACK, token.RBRACK)
		if openIdx >= 0 {
			if typ, ok := expressionTypeAtToken(model, path, tokens[openIdx]); ok {
				if p, n, rec, found := extractRecord(typ); found {
					return p, n, rec
				}
			}
			if openIdx > 0 && tokens[openIdx-1].TokenKind == token.IDENT {
				if arrTyp := s.resolveIdentifierType(path, text, program, model, tokens[openIdx-1].Literal, position); arrTyp != nil {
					if arr, ok := arrTyp.(*typechecker.ArrayType); ok {
						if p, n, rec, found := extractRecord(arr.ElementType); found {
							return p, n, rec
						}
					}
				}
			}
		}
	}
	return "", "", nil
}

// matchingOpenToken walks backwards from closeIdx to find the matching openKind token.
func matchingOpenToken(tokens []token.Token, closeIdx int, openKind, closeKind token.TokenKind) int {
	depth := 0
	for i := closeIdx; i >= 0; i-- {
		switch tokens[i].TokenKind {
		case closeKind:
			depth++
		case openKind:
			depth--
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

// resolveIdentifierType resolves the checked type of a local, parameter, or
// top-level identifier name at position.
func (s *Server) resolveIdentifierType(path, text string, program *ast.Program, model *compiler.SemanticModel, name string, position lsp.Position) typechecker.Type {
	if fn := enclosingFunction(program, position.Line+1); fn != nil {
		if typ := checkedLocalType(model, path, fn, name, position.Line+1); typ != nil {
			return typ
		}
	}
	if model != nil && model.TypeChecker != nil {
		if scheme, ok := model.TypeChecker.Env().Get(name); ok && scheme != nil && scheme.Type != nil {
			return scheme.Type
		}
	}
	return nil
}

// resolveCalleeReturnType finds the return type of a callee ending at calleeIdx.
func (s *Server) resolveCalleeReturnType(path, text string, program *ast.Program, model *compiler.SemanticModel, tokens []token.Token, calleeIdx int, position lsp.Position) (typechecker.Type, string, string) {
	if calleeIdx < 0 || tokens[calleeIdx].TokenKind != token.IDENT {
		return nil, "", ""
	}
	impMap := importsMap(program)
	calleeName := tokens[calleeIdx].Literal

	// Qualified call: alias.member(...)
	if calleeIdx >= 2 && tokens[calleeIdx-1].TokenKind == token.DOT && tokens[calleeIdx-2].TokenKind == token.IDENT {
		leftName := tokens[calleeIdx-2].Literal
		if imp, isImp := impMap[leftName]; isImp && imp.Path != nil {
			importPath := imp.Path.Value
			if model != nil && model.TypeChecker != nil {
				if scheme, ok := model.TypeChecker.Env().Get(modules.Mangle(importPath, calleeName)); ok && scheme != nil {
					if fnTyp, isFn := scheme.Type.(*typechecker.FunctionType); isFn && fnTyp.ReturnType != nil {
						return fnTyp.ReturnType, "", ""
					}
				}
			}
			sources, _ := s.resolveImportSources(filepath.Dir(path), importPath)
			if stmt, _, _, ok := findDeclarationInSources(sources, calleeName, true); ok {
				if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.ReturnType != nil {
					p, n := splitTypeOwner(fn.ReturnType.String(), nil)
					if p == "" {
						p = importPath
					}
					return nil, p, n
				}
			}
			return nil, "", ""
		}
		// Method call: recv.method(...)
		recvPkg, recvType, _ := s.resolveReceiverRecordType(path, text, program, model, tokens, calleeIdx-1, position)
		if recvType != "" {
			var sources []packageSourceFile
			if recvPkg != "" {
				sources, _ = s.resolveImportSources(filepath.Dir(path), recvPkg)
			} else {
				sources = s.packageSourceFiles(path, text, program)
			}
			if fn, _, ok := findMethodInSources(sources, recvType, calleeName); ok && fn.ReturnType != nil {
				p, n := splitTypeOwner(fn.ReturnType.String(), impMap)
				if p == "" {
					p = recvPkg
				}
				return nil, p, n
			}
		}
		return nil, "", ""
	}

	// Unqualified call: fn(...)
	if model != nil && model.TypeChecker != nil {
		if scheme, ok := model.TypeChecker.Env().Get(calleeName); ok && scheme != nil {
			if fnTyp, isFn := scheme.Type.(*typechecker.FunctionType); isFn && fnTyp.ReturnType != nil {
				return fnTyp.ReturnType, "", ""
			}
		}
	}
	sources := s.packageSourceFiles(path, text, program)
	if stmt, _, _, ok := findDeclarationInSources(sources, calleeName, false); ok {
		if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.ReturnType != nil {
			p, n := splitTypeOwner(fn.ReturnType.String(), impMap)
			return nil, p, n
		}
	}
	return nil, "", ""
}

// inferLocalTypeFromExpr infers a type name or checked type from a local's
// initializer expression when the checker has not compiled this local yet.
func (s *Server) inferLocalTypeFromExpr(path, text string, program *ast.Program, model *compiler.SemanticModel, expr ast.Expression, position lsp.Position) (typechecker.Type, string, string) {
	if expr == nil {
		return nil, "", ""
	}
	impMap := importsMap(program)
	switch e := expr.(type) {
	case *ast.RecordLiteral:
		if e.TypeName != nil {
			p, n := splitTypeOwner(e.TypeName.Value, impMap)
			return nil, p, n
		}
	case *ast.InvocationExpression:
		if e.Function == nil {
			return nil, "", ""
		}
		switch fn := e.Function.(type) {
		case *ast.Identifier:
			if model != nil && model.TypeChecker != nil {
				if scheme, ok := model.TypeChecker.Env().Get(fn.Value); ok && scheme != nil {
					if ft, isFn := scheme.Type.(*typechecker.FunctionType); isFn && ft.ReturnType != nil {
						return ft.ReturnType, "", ""
					}
				}
			}
			sources := s.packageSourceFiles(path, text, program)
			if stmt, _, _, ok := findDeclarationInSources(sources, fn.Value, false); ok {
				if fs, isFn := stmt.(*ast.FunctionStatement); isFn && fs.ReturnType != nil {
					p, n := splitTypeOwner(fs.ReturnType.String(), impMap)
					return nil, p, n
				}
			}
		case *ast.IndexExpression:
			if fn.Dot {
				if left, okL := fn.Left.(*ast.Identifier); okL {
					if member, okM := fn.Index.(*ast.Identifier); okM {
						if imp, isImp := impMap[left.Value]; isImp && imp.Path != nil {
							importPath := imp.Path.Value
							if model != nil && model.TypeChecker != nil {
								if scheme, ok := model.TypeChecker.Env().Get(modules.Mangle(importPath, member.Value)); ok && scheme != nil {
									if ft, isFn := scheme.Type.(*typechecker.FunctionType); isFn && ft.ReturnType != nil {
										return ft.ReturnType, "", ""
									}
								}
							}
							sources, _ := s.resolveImportSources(filepath.Dir(path), importPath)
							if stmt, _, _, ok := findDeclarationInSources(sources, member.Value, true); ok {
								if fs, isFn := stmt.(*ast.FunctionStatement); isFn && fs.ReturnType != nil {
									p, n := splitTypeOwner(fs.ReturnType.String(), nil)
									if p == "" {
										p = importPath
									}
									return nil, p, n
								}
							}
						}
					}
				}
			}
		}
	}
	return nil, "", ""
}

// ============================================================================
// 1. Rich Typed Hover (LE-10)
// ============================================================================

func (s *Server) richHover(path string, position lsp.Position) interface{} {
	text, ok := s.document(path)
	if !ok {
		return nil
	}
	tokens := tokensOf(text)
	tok, index, found := identifierAt(tokens, position)
	if !found {
		return nil
	}

	name := tok.Literal
	program := parseProgram(text)
	currentModel := s.modelForFile(path)
	checkedModel := s.checkedModelForFile(path)
	model := currentModel
	if model == nil {
		model = checkedModel
	}
	impMap := importsMap(program)

	// 1. Member / field / variant after a dot (`.`).
	if index > 0 && tokens[index-1].TokenKind == token.DOT {
		if sig, doc := s.hoverAfterDot(path, text, program, model, tokens, index, position); sig != "" {
			return formatHoverResult(sig, doc, tok)
		}
		return nil
	}

	// 2. Import alias (e.g. `geo` in `geo := import("...")` or `geo.make`).
	if imp, isImp := impMap[name]; isImp && imp.Path != nil {
		sig := fmt.Sprintf("import %s = %q", name, imp.Path.Value)
		doc := docCommentBefore(text, imp.Token.Line)
		return formatHoverResult(sig, doc, tok)
	}

	// 3. Enclosing function locals, parameters, receiver, and pattern bindings.
	if fn := enclosingFunction(program, position.Line+1); fn != nil {
		if fn.Name == nil || !sameTokenPos(tok, fn.Name.Token) {
			if sig, doc, handled := s.hoverLocal(path, text, program, currentModel, checkedModel, fn, tok, position); handled {
				return formatHoverResult(sig, doc, tok)
			}
		}
	}

	// 4. Top-level declarations (theorems, protocols, functions, types, vars, prelude).
	if sig, doc := s.hoverTopLevel(path, text, program, currentModel, checkedModel, tok); sig != "" {
		return formatHoverResult(sig, doc, tok)
	}

	return nil
}

func (s *Server) hoverAfterDot(path, text string, program *ast.Program, model *compiler.SemanticModel, tokens []token.Token, index int, position lsp.Position) (string, string) {
	name := tokens[index].Literal
	dotTok := tokens[index-1]
	dir := filepath.Dir(path)
	impMap := importsMap(program)

	// Case A: Qualified package member (`alias.member`).
	if index >= 2 && tokens[index-2].TokenKind == token.IDENT {
		if imp, isImp := impMap[tokens[index-2].Literal]; isImp && imp.Path != nil {
			importPath := imp.Path.Value
			sources, _ := s.resolveImportSources(dir, importPath)
			declStmt, declFile, declTok, hasDecl := findDeclarationInSources(sources, name, true)
			doc := ""
			if hasDecl {
				doc = docCommentBefore(declFile.Text, declTok.Line)
			}
			// Theorem declared in imported package.
			if fn, isFn := declStmt.(*ast.FunctionStatement); isFn && fn.Theorem {
				return formatTheoremSignature(fn), doc
			}
			// Protocol declared in imported package.
			if proto, isProto := declStmt.(*ast.ProtocolDeclaration); isProto {
				return "protocol " + proto.Name.Value, doc
			}
			// Type / interface declaration: show rich type header if available.
			if adt, isADT := declStmt.(*ast.ADTType); isADT {
				if adt.Opaque {
					return fmt.Sprintf("%s: type (opaque)", name), doc
				}
				return formatADTHeader(adt), doc
			}
			if iface, isIface := declStmt.(*ast.InterfaceType); isIface {
				return iface.Name.Value + ": interface", doc
			}
			// Value / function member: consult checked model first.
			if model != nil && model.TypeChecker != nil {
				internal := modules.Mangle(importPath, name)
				if scheme, ok := model.TypeChecker.Env().Get(internal); ok && scheme != nil && scheme.Type != nil {
					return fmt.Sprintf("%s: %s", name, formatCheckedType(model.TypeChecker, scheme.Type)), doc
				}
			}
			// Fallback to imported source AST (covers newly added stdlib/local imports before compile).
			if hasDecl {
				if _, sig, _, ok := formatASTDeclaration(declStmt); ok {
					return sig, doc
				}
			}
			return "", ""
		}
	}

	// Case B: Sum-type variant (`.Line`, `.Dot`, `Shape.Line`, match arm `.Line(n)`).
	firstRune, _ := utf8.DecodeRuneInString(name)
	isBare := isBareVariantDot(tokens, index-1)
	isQualifiedVariant := index >= 2 && tokens[index-2].TokenKind == token.IDENT && unicode.IsUpper(firstRune) && func() bool {
		prevFirst, _ := utf8.DecodeRuneInString(tokens[index-2].Literal)
		return unicode.IsUpper(prevFirst)
	}()
	if (isBare && unicode.IsUpper(firstRune)) || isQualifiedVariant {
		if sig, doc := s.hoverVariant(path, text, program, model, tokens, index, dotTok, isQualifiedVariant); sig != "" {
			return sig, doc
		}
	}

	// Case C: Record field or method (`p.x`, `geo.origin().x`, `.x`).
	// 1. Checked expression type recorded on the `.` token of the IndexExpression.
	recvPkg, recvType, recvRec := s.resolveReceiverRecordType(path, text, program, model, tokens, index-1, position)
	fieldDoc := ""
	if recvType != "" {
		var srcs []packageSourceFile
		if recvPkg != "" {
			srcs, _ = s.resolveImportSources(dir, recvPkg)
		} else {
			srcs = s.packageSourceFiles(path, text, program)
		}
		if field, src, ok := findStructFieldInSources(srcs, recvType, name); ok {
			fieldDoc = docCommentBefore(src.Text, field.Token.Line)
		} else if method, src, ok := findMethodInSources(srcs, recvType, name); ok {
			methodDoc := docCommentBefore(src.Text, method.Name.Token.Line)
			if typ, ok := expressionTypeAtToken(model, path, dotTok); ok {
				return fmt.Sprintf("%s: %s", name, formatCheckedType(model.TypeChecker, typ)), methodDoc
			}
			return formatASTFunctionSignature(method), methodDoc
		}
	}

	if typ, ok := expressionTypeAtToken(model, path, dotTok); ok {
		return fmt.Sprintf("%s: %s", name, formatCheckedType(model.TypeChecker, typ)), fieldDoc
	}

	// 2. Look up field in resolved RecordType (or model.TypeChecker.RecordFields).
	if recvRec != nil {
		if ft := recvRec.Fields[name]; ft != nil {
			var tc *typechecker.TypeChecker
			if model != nil {
				tc = model.TypeChecker
			}
			return fmt.Sprintf("%s: %s", name, formatCheckedType(tc, ft)), fieldDoc
		}
	}
	if recvType != "" && model != nil && model.TypeChecker != nil {
		lookup := recvType
		if recvPkg != "" {
			lookup = modules.Mangle(recvPkg, recvType)
		}
		if _, fields, ok := model.TypeChecker.RecordFields(lookup); ok {
			if ft := fields[name]; ft != nil {
				return fmt.Sprintf("%s: %s", name, formatCheckedType(model.TypeChecker, ft)), fieldDoc
			}
		}
	}
	if recvType != "" {
		var srcs []packageSourceFile
		if recvPkg != "" {
			srcs, _ = s.resolveImportSources(dir, recvPkg)
		} else {
			srcs = s.packageSourceFiles(path, text, program)
		}
		if field, src, ok := findStructFieldInSources(srcs, recvType, name); ok {
			doc := docCommentBefore(src.Text, field.Token.Line)
			if field.Value != nil {
				return fmt.Sprintf("%s: %s", name, field.Value.String()), doc
			}
			return name, doc
		}
	}

	return "", ""
}

func (s *Server) hoverVariant(path, text string, program *ast.Program, model *compiler.SemanticModel, tokens []token.Token, index int, dotTok token.Token, qualified bool) (string, string) {
	variantName := tokens[index].Literal
	dir := filepath.Dir(path)
	impMap := importsMap(program)

	// 1. Checked expression type on the `.` token of VariantExpression.
	if model != nil && model.TypeChecker != nil {
		if typ, ok := expressionTypeAtToken(model, path, dotTok); ok {
			if adtName, variants, _, hasVars := model.TypeChecker.ADTVariantsOf(typ); hasVars {
				owner := modules.DemangleText(model.TypeChecker.SourceSpellingOfName(adtName))
				for _, v := range variants {
					if v.Name == variantName {
						doc := s.variantDocComment(path, text, program, adtName, variantName, impMap)
						if v.Payload != nil {
							return fmt.Sprintf("%s::%s(%s)", owner, variantName, formatCheckedType(model.TypeChecker, v.Payload)), doc
						}
						return fmt.Sprintf("%s::%s", owner, variantName), doc
					}
				}
			}
		}
		// Try VariantNames recorded on dotTok.
		stamped := dotTok
		stamped.SemanticContext = semanticContextForFile(model, path)
		if sym, decl, ok := model.TypeChecker.VariantNames(&ast.VariantExpression{Token: stamped}); ok {
			adtName := decl
			if adtName == "" {
				adtName = sym
			}
			if adtName != "" {
				owner := modules.DemangleText(model.TypeChecker.SourceSpellingOfName(adtName))
				if variants, hasVars := model.TypeChecker.ADTVariants(adtName); hasVars {
					for _, v := range variants {
						if v.Name == variantName {
							doc := s.variantDocComment(path, text, program, adtName, variantName, impMap)
							if v.Payload != nil {
								return fmt.Sprintf("%s::%s(%s)", owner, variantName, formatCheckedType(model.TypeChecker, v.Payload)), doc
							}
							return fmt.Sprintf("%s::%s", owner, variantName), doc
						}
					}
				}
			}
		}
		// Match pattern `.Variant`: resolve from enclosing match scrutinee's checked type.
		if scrType := enclosingMatchScrutineeType(program, model, path, dotTok); scrType != nil {
			if adtName, variants, _, hasVars := model.TypeChecker.ADTVariantsOf(scrType); hasVars {
				owner := modules.DemangleText(model.TypeChecker.SourceSpellingOfName(adtName))
				for _, v := range variants {
					if v.Name == variantName {
						doc := s.variantDocComment(path, text, program, adtName, variantName, impMap)
						if v.Payload != nil {
							return fmt.Sprintf("%s::%s(%s)", owner, variantName, formatCheckedType(model.TypeChecker, v.Payload)), doc
						}
						return fmt.Sprintf("%s::%s", owner, variantName), doc
					}
				}
			}
		}
	}

	// 2. Fallback: find ADT declaration in current package or imported packages.
	wantADT := ""
	if qualified {
		wantADT = tokens[index-2].Literal
	}
	if adt, v, src, ok := findVariantInSources(s.packageSourceFiles(path, text, program), wantADT, variantName); ok {
		doc := docCommentBefore(src.Text, adt.Name.Token.Line)
		if v.Payload != nil {
			return fmt.Sprintf("%s::%s(%s)", adt.Name.Value, variantName, v.Payload.String()), doc
		}
		return fmt.Sprintf("%s::%s", adt.Name.Value, variantName), doc
	}
	for _, imp := range impMap {
		if imp == nil || imp.Path == nil {
			continue
		}
		sources, _ := s.resolveImportSources(dir, imp.Path.Value)
		if adt, v, src, ok := findVariantInSources(sources, wantADT, variantName); ok && adt.Exported && !adt.Opaque {
			doc := docCommentBefore(src.Text, adt.Name.Token.Line)
			owner := imp.Path.Value + "." + adt.Name.Value
			if v.Payload != nil {
				return fmt.Sprintf("%s::%s(%s)", owner, variantName, v.Payload.String()), doc
			}
			return fmt.Sprintf("%s::%s", owner, variantName), doc
		}
	}
	return "", ""
}

func (s *Server) variantDocComment(path, text string, program *ast.Program, adtName, variantName string, impMap map[string]*ast.ImportStatement) string {
	pkgPath, shortADT := splitTypeOwner(adtName, impMap)
	var srcs []packageSourceFile
	if pkgPath != "" {
		srcs, _ = s.resolveImportSources(filepath.Dir(path), pkgPath)
	} else {
		srcs = s.packageSourceFiles(path, text, program)
	}
	if adt, _, src, ok := findVariantInSources(srcs, shortADT, variantName); ok && adt.Name != nil {
		return docCommentBefore(src.Text, adt.Name.Token.Line)
	}
	return ""
}

func (s *Server) hoverLocal(path, text string, program *ast.Program, currentModel, checkedModel *compiler.SemanticModel, fn *ast.FunctionStatement, tok token.Token, position lsp.Position) (string, string, bool) {
	name := tok.Literal
	model := currentModel
	if model == nil {
		model = checkedModel
	}

	// Receiver parameter.
	if fn.Receiver != nil && fn.Receiver.Name != nil && fn.Receiver.Name.Value == name {
		if typ, ok := expressionTypeAtToken(model, path, tok); ok {
			return fmt.Sprintf("%s: %s (parameter)", name, formatCheckedType(model.TypeChecker, typ)), "", true
		}
		if fn.Receiver.Type != nil {
			return fmt.Sprintf("%s: %s (parameter)", name, fn.Receiver.Type.String()), "", true
		}
		return name + " (parameter)", "", true
	}

	// Function parameters.
	for _, parameter := range fn.Parameters {
		if parameter != nil && parameter.Name != nil && parameter.Name.Value == name {
			if currentModel != nil {
				if typ, ok := expressionTypeAtToken(currentModel, path, tok); ok {
					return fmt.Sprintf("%s: %s (parameter)", name, formatCheckedType(currentModel.TypeChecker, typ)), "", true
				}
			}
			if parameter.Type != nil {
				return fmt.Sprintf("%s: %s (parameter)", name, parameter.Type.String()), "", true
			}
			if typ, ok := expressionTypeAtToken(model, path, tok); ok {
				return fmt.Sprintf("%s: %s (parameter)", name, formatCheckedType(model.TypeChecker, typ)), "", true
			}
			return name + " (parameter)", "", true
		}
	}

	// Local variable declarations in enclosing function.
	var matchedDecl *ast.VariableDeclaration
	walkAllDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
		if decl == nil || decl.Name == nil || decl.Name.Value != name {
			return
		}
		if decl.Name.Token.Line <= position.Line+1 {
			if matchedDecl == nil || decl.Name.Token.Line >= matchedDecl.Name.Token.Line {
				matchedDecl = decl
			}
		}
	})
	if matchedDecl != nil {
		doc := docCommentBefore(text, matchedDecl.Name.Token.Line)
		// 1. Checked type at expression token (use site) from currentModel / checkedModel.
		if typ, ok := expressionTypeAtToken(model, path, tok); ok {
			return fmt.Sprintf("%s: %s", name, formatCheckedType(model.TypeChecker, typ)), doc, true
		}
		// 2. CheckedDeclarationType for the variable declaration (covers declaration site `p := geo.make(...)`!).
		if typ := checkedLocalType(model, path, fn, name, matchedDecl.Name.Token.Line); typ != nil {
			return fmt.Sprintf("%s: %s", name, formatCheckedType(model.TypeChecker, typ)), doc, true
		}
		// 3. Explicit type annotation in the current document.
		if matchedDecl.Type != nil {
			return fmt.Sprintf("%s: %s", name, matchedDecl.Type.String()), doc, true
		}
		// 4. Infer from initializer call/literal even before the file compiles.
		if typ, pkg, typeName := s.inferLocalTypeFromExpr(path, text, program, model, matchedDecl.Value, position); typ != nil || typeName != "" {
			if typ != nil {
				var tc *typechecker.TypeChecker
				if model != nil {
					tc = model.TypeChecker
				}
				return fmt.Sprintf("%s: %s", name, formatCheckedType(tc, typ)), doc, true
			}
			if pkg != "" {
				return fmt.Sprintf("%s: %s.%s", name, pkg, typeName), doc, true
			}
			return fmt.Sprintf("%s: %s", name, typeName), doc, true
		}
		// 5. Safe fallback (handles matchedDecl.Value == nil without panicking).
		if matchedDecl.Value == nil {
			return name, doc, true
		}
		return fmt.Sprintf("%s := %s", name, truncateRunes(matchedDecl.Value.String(), 60)), doc, true
	}

	// Pattern bindings in match arms (e.g. `.Line(n) => n`).
	var boundIdent *ast.Identifier
	var boundVariant *ast.VariantPattern
	walkPatternBindings(fn.Body, func(ident *ast.Identifier, variant *ast.VariantPattern, _ *ast.MatchExpression) {
		if ident.Value == name && boundIdent == nil {
			boundIdent = ident
			boundVariant = variant
		}
	})
	if boundIdent != nil {
		if typ, ok := expressionTypeAtToken(model, path, tok); ok {
			return fmt.Sprintf("%s: %s", name, formatCheckedType(model.TypeChecker, typ)), "", true
		}
		if boundVariant != nil && boundVariant.Variant != nil {
			if _, v, _, ok := findVariantInSources(s.packageSourceFiles(path, text, program), "", boundVariant.Variant.Value); ok && v.Payload != nil {
				return fmt.Sprintf("%s: %s", name, v.Payload.String()), "", true
			}
		}
		return name, "", true
	}

	return "", "", false
}

func (s *Server) hoverTopLevel(path, text string, program *ast.Program, currentModel, checkedModel *compiler.SemanticModel, tok token.Token) (string, string) {
	name := tok.Literal
	dir := filepath.Dir(path)
	model := currentModel
	if model == nil {
		model = checkedModel
	}
	pkgSources := s.packageSourceFiles(path, text, program)
	declStmt, declFile, declTok, hasLocalDecl := findDeclarationInSources(pkgSources, name, false)
	doc := ""
	if hasLocalDecl {
		doc = docCommentBefore(declFile.Text, declTok.Line)
	}

	// Theorems always render `theorem <name>(...): Bool` (not plain `fn`).
	if fn, isFn := declStmt.(*ast.FunctionStatement); isFn && fn.Theorem {
		return formatTheoremSignature(fn), doc
	}
	// Protocols always render `protocol <name>`.
	if proto, isProto := declStmt.(*ast.ProtocolDeclaration); isProto {
		return "protocol " + proto.Name.Value, doc
	}
	// Types and interfaces render their structural/sum header rather than `P: P`.
	if adt, isADT := declStmt.(*ast.ADTType); isADT {
		return formatADTHeader(adt), doc
	}
	if iface, isIface := declStmt.(*ast.InterfaceType); isIface {
		return iface.Name.Value + ": interface", doc
	}

	// When the current package checks cleanly, prefer the live checked model.
	if currentModel != nil && currentModel.TypeChecker != nil {
		if scheme, ok := currentModel.TypeChecker.Env().Get(name); ok && scheme != nil && scheme.Type != nil {
			return fmt.Sprintf("%s: %s", name, formatCheckedType(currentModel.TypeChecker, scheme.Type)), doc
		}
		if typ, ok := expressionTypeAtToken(currentModel, path, tok); ok {
			return fmt.Sprintf("%s: %s", name, formatCheckedType(currentModel.TypeChecker, typ)), doc
		}
	}

	// When the current document does not compile (currentModel == nil):
	// For an explicitly declared function in the current document, prefer the
	// live syntax so mid-edit signature changes appear immediately.
	if currentModel == nil && hasLocalDecl && sameFilePath(declFile.Path, path) {
		if fn, isFn := declStmt.(*ast.FunctionStatement); isFn {
			return formatASTFunctionSignature(fn), doc
		}
	}

	// Fall back to the last-good checked model for sibling-file functions,
	// inferred globals, and stdlib/prelude bindings.
	if checkedModel != nil && checkedModel.TypeChecker != nil {
		if scheme, ok := checkedModel.TypeChecker.Env().Get(name); ok && scheme != nil && scheme.Type != nil {
			return fmt.Sprintf("%s: %s", name, formatCheckedType(checkedModel.TypeChecker, scheme.Type)), doc
		}
		if typ, ok := expressionTypeAtToken(checkedModel, path, tok); ok {
			return fmt.Sprintf("%s: %s", name, formatCheckedType(checkedModel.TypeChecker, typ)), doc
		}
	}

	// Check selective / open imports when uncompiled.
	if selPath, ok := selectiveImportsMap(program)[name]; ok {
		sources, _ := s.resolveImportSources(dir, selPath)
		if stmt, src, t, found := findDeclarationInSources(sources, name, true); found {
			if _, sig, _, ok := formatASTDeclaration(stmt); ok {
				return sig, docCommentBefore(src.Text, t.Line)
			}
		}
	}
	for _, openPath := range openImportsList(program) {
		sources, _ := s.resolveImportSources(dir, openPath)
		if stmt, src, t, found := findDeclarationInSources(sources, name, true); found {
			if _, sig, _, ok := formatASTDeclaration(stmt); ok {
				return sig, docCommentBefore(src.Text, t.Line)
			}
		}
	}

	// Last resort: package AST syntax (handles d.Value == nil safely).
	if hasLocalDecl {
		if _, sig, _, ok := formatASTDeclaration(declStmt); ok {
			return sig, doc
		}
	}

	return "", ""
}

// ============================================================================
// 2. Cross-Package, Field & Variant Go-to-Definition (LE-10)
// ============================================================================

func (s *Server) richDefinition(path string, position lsp.Position) interface{} {
	text, ok := s.document(path)
	if !ok {
		return nil
	}
	tokens := tokensOf(text)
	tok, index, found := identifierAt(tokens, position)
	if !found {
		return nil
	}
	name := tok.Literal
	dir := filepath.Dir(path)
	program := parseProgram(text)
	model := s.bestModelForFile(path)
	impMap := importsMap(program)

	// 1. After a dot (`.`): qualified package member, variant, or record field/method.
	if index > 0 && tokens[index-1].TokenKind == token.DOT {
		return s.definitionAfterDot(path, text, program, model, tokens, index, position)
	}

	// 2. Locals, parameters, receiver, and pattern bindings in enclosing function.
	if fn := enclosingFunction(program, position.Line+1); fn != nil && (fn.Name == nil || !sameTokenPos(tok, fn.Name.Token)) {
		if fn.Receiver != nil && fn.Receiver.Name != nil && fn.Receiver.Name.Value == name {
			return wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(fn.Receiver.Name.Token))}
		}
		for _, parameter := range fn.Parameters {
			if parameter != nil && parameter.Name != nil && parameter.Name.Value == name {
				return wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(parameter.Name.Token))}
			}
		}
		var localSite *token.Token
		walkAllDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
			if decl != nil && decl.Name != nil && decl.Name.Value == name && decl.Name.Token.Line <= position.Line+1 {
				t := decl.Name.Token
				if localSite == nil || t.Line >= localSite.Line {
					localSite = &t
				}
			}
		})
		if localSite != nil {
			return wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(*localSite))}
		}
		var patSite *token.Token
		walkPatternBindings(fn.Body, func(ident *ast.Identifier, _ *ast.VariantPattern, _ *ast.MatchExpression) {
			if ident.Value == name && patSite == nil {
				t := ident.Token
				patSite = &t
			}
		})
		if patSite != nil {
			return wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(*patSite))}
		}
	}

	// 3. Import alias -> jump to its import declaration.
	if imp, isImp := impMap[name]; isImp {
		targetTok := imp.Token
		if imp.Alias != nil {
			targetTok = imp.Alias.Token
		}
		return wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(targetTok))}
	}

	// 4. Same-file and sibling-file top-level declarations in the current package.
	pkgSources := s.packageSourceFiles(path, text, program)
	if _, src, declTok, ok := findDeclarationInSources(pkgSources, name, false); ok {
		return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(declTok))}
	}

	// 5. Selective and open imports across workspace packages.
	if selPath, ok := selectiveImportsMap(program)[name]; ok {
		sources, isStd := s.resolveImportSources(dir, selPath)
		if !isStd {
			if _, src, declTok, found := findDeclarationInSources(sources, name, true); found {
				return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(declTok))}
			}
		}
	}
	for _, openPath := range openImportsList(program) {
		sources, isStd := s.resolveImportSources(dir, openPath)
		if isStd {
			continue
		}
		if _, src, declTok, found := findDeclarationInSources(sources, name, true); found {
			return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(declTok))}
		}
	}

	return nil
}

func (s *Server) definitionAfterDot(path, text string, program *ast.Program, model *compiler.SemanticModel, tokens []token.Token, index int, position lsp.Position) interface{} {
	name := tokens[index].Literal
	dotTok := tokens[index-1]
	dir := filepath.Dir(path)
	impMap := importsMap(program)

	// Case A: Cross-package `alias.member` definition.
	if index >= 2 && tokens[index-2].TokenKind == token.IDENT {
		if imp, isImp := impMap[tokens[index-2].Literal]; isImp && imp.Path != nil {
			sources, isStd := s.resolveImportSources(dir, imp.Path.Value)
			if isStd {
				return nil
			}
			if _, src, declTok, found := findDeclarationInSources(sources, name, true); found {
				return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(declTok))}
			}
			// Also check non-exported declarations if the user is editing across packages.
			if _, src, declTok, found := findDeclarationInSources(sources, name, false); found {
				return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(declTok))}
			}
			return nil
		}
	}

	// Case B: Variant reference (`.Line`, `.Dot`, `Shape.Line`, match arm `.Line(n)`).
	firstRune, _ := utf8.DecodeRuneInString(name)
	isBare := isBareVariantDot(tokens, index-1)
	isQualifiedVariant := index >= 2 && tokens[index-2].TokenKind == token.IDENT && unicode.IsUpper(firstRune) && func() bool {
		prevFirst, _ := utf8.DecodeRuneInString(tokens[index-2].Literal)
		return unicode.IsUpper(prevFirst)
	}()
	if (isBare && unicode.IsUpper(firstRune)) || isQualifiedVariant {
		if loc := s.definitionOfVariant(path, text, program, model, tokens, index, dotTok, isQualifiedVariant); loc != nil {
			return loc
		}
	}

	// Case C: Record field or method (`p.x`, `geo.origin().x`, `self.x`).
	recvPkg, recvType, _ := s.resolveReceiverRecordType(path, text, program, model, tokens, index-1, position)
	if recvType != "" {
		var sources []packageSourceFile
		isStd := false
		if recvPkg != "" {
			sources, isStd = s.resolveImportSources(dir, recvPkg)
		} else {
			sources = s.packageSourceFiles(path, text, program)
		}
		if !isStd {
			if field, src, ok := findStructFieldInSources(sources, recvType, name); ok {
				return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(field.Token))}
			}
			if method, src, ok := findMethodInSources(sources, recvType, name); ok && method.Name != nil {
				return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(method.Name.Token))}
			}
		}
	}

	// Fallback for Elm accessor `.field` or uncompiled struct field in current package.
	if field, src, ok := findStructFieldInSources(s.packageSourceFiles(path, text, program), "", name); ok {
		return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(field.Token))}
	}

	return nil
}

func (s *Server) definitionOfVariant(path, text string, program *ast.Program, model *compiler.SemanticModel, tokens []token.Token, index int, dotTok token.Token, qualified bool) interface{} {
	variantName := tokens[index].Literal
	dir := filepath.Dir(path)
	impMap := importsMap(program)

	// 1. Determine owning ADT via checked model.
	var ownerRaw string
	if model != nil && model.TypeChecker != nil {
		if typ, ok := expressionTypeAtToken(model, path, dotTok); ok {
			if adtName, _, _, hasVars := model.TypeChecker.ADTVariantsOf(typ); hasVars {
				ownerRaw = adtName
			}
		}
		if ownerRaw == "" {
			stamped := dotTok
			stamped.SemanticContext = semanticContextForFile(model, path)
			if sym, decl, ok := model.TypeChecker.VariantNames(&ast.VariantExpression{Token: stamped}); ok {
				if decl != "" {
					ownerRaw = decl
				} else {
					ownerRaw = sym
				}
			}
		}
		if ownerRaw == "" {
			if scrType := enclosingMatchScrutineeType(program, model, path, dotTok); scrType != nil {
				if adtName, _, _, hasVars := model.TypeChecker.ADTVariantsOf(scrType); hasVars {
					ownerRaw = adtName
				}
			}
		}
	}
	if ownerRaw != "" {
		pkgPath, shortADT := splitTypeOwner(ownerRaw, impMap)
		if pkgPath != "" {
			sources, isStd := s.resolveImportSources(dir, pkgPath)
			if !isStd {
				if _, v, src, ok := findVariantInSources(sources, shortADT, variantName); ok && v.Name != nil {
					return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(v.Name.Token))}
				}
			}
		} else {
			if _, v, src, ok := findVariantInSources(s.packageSourceFiles(path, text, program), shortADT, variantName); ok && v.Name != nil {
				return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(v.Name.Token))}
			}
		}
	}

	// 2. Search current package, then imported workspace packages.
	wantADT := ""
	if qualified {
		wantADT = tokens[index-2].Literal
	}
	if _, v, src, ok := findVariantInSources(s.packageSourceFiles(path, text, program), wantADT, variantName); ok && v.Name != nil {
		return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(v.Name.Token))}
	}
	for _, imp := range impMap {
		if imp == nil || imp.Path == nil {
			continue
		}
		sources, isStd := s.resolveImportSources(dir, imp.Path.Value)
		if isStd {
			continue
		}
		if adt, v, src, ok := findVariantInSources(sources, wantADT, variantName); ok && adt.Exported && v.Name != nil {
			return wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(v.Name.Token))}
		}
	}
	return nil
}

// ============================================================================
// 3. Nested Document Symbols (LE-14, LE-21)
// ============================================================================

func (s *Server) richDocumentSymbols(path string) interface{} {
	text, ok := s.document(path)
	if !ok {
		return []interface{}{}
	}
	program := parseProgram(text)
	if program == nil {
		return []interface{}{}
	}
	return documentSymbolsForStatements(program.Statements)
}

func documentSymbolsForStatements(stmts []ast.Statement) []map[string]interface{} {
	out := []map[string]interface{}{}
	for _, stmt := range stmts {
		sym := documentSymbolForStatement(stmt)
		if sym != nil {
			out = append(out, sym)
		}
	}
	return out
}

func rangeFromTokens(startTok, endTok token.Token) lsp.Range {
	sel := tokenRange(startTok)
	full := sel
	if endTok.Line > 0 {
		if endTok.Synthetic && endTok.Column <= 1 && endTok.Line > startTok.Line {
			// A layout-synthesized closing brace sits at column 1 of the
			// following declaration's line; end the symbol on the prior line
			// so adjacent layout-style declarations do not overlap.
			endPos := lsp.Position{Line: endTok.Line - 2, Character: 0}
			if comparePos(endPos, full.End) > 0 {
				full.End = endPos
			}
		} else {
			endPos := endTokenPosition(endTok)
			if comparePos(endPos, full.End) > 0 {
				full.End = endPos
			}
		}
	}
	return full
}

func documentSymbolForStatement(stmt ast.Statement) map[string]interface{} {
	switch d := stmt.(type) {
	case *ast.FunctionStatement:
		if d.Name == nil {
			return nil
		}
		kind := 12 // Function
		if d.Receiver != nil {
			kind = 6 // Method
		}
		sel := tokenRange(d.Name.Token)
		full := rangeFromTokens(d.Name.Token, d.EndToken)
		if d.Token.Line > 0 {
			full = expandRange(full, tokenRange(d.Token))
		}
		sym := map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           kind,
			"range":          wireRng(full),
			"selectionRange": wireRng(sel),
		}
		if d.Theorem {
			sym["detail"] = "theorem"
		}
		return sym

	case *ast.VariableDeclaration:
		if d.Name == nil {
			return nil
		}
		sel := tokenRange(d.Name.Token)
		sym := map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           13, // Variable
			"range":          wireRng(sel),
			"selectionRange": wireRng(sel),
		}
		if d.Type != nil {
			sym["detail"] = d.Type.String()
		}
		return sym

	case *ast.ADTType:
		if d.Name == nil {
			return nil
		}
		sel := tokenRange(d.Name.Token)
		full := rangeFromTokens(d.Name.Token, d.EndToken)
		kind := 10 // Enum
		var children []map[string]interface{}

		if rec := recordOf(d); rec != nil {
			kind = 23 // Struct
			if rec.EndToken.Line > 0 {
				full = expandRange(full, tokenRange(rec.EndToken))
			}
			for _, f := range rec.FieldOrder {
				fSel := tokenRange(f.Token)
				full = expandRange(full, fSel)
				child := map[string]interface{}{
					"name":           f.Name,
					"kind":           8, // Field
					"range":          wireRng(fSel),
					"selectionRange": wireRng(fSel),
				}
				if f.Value != nil {
					child["detail"] = f.Value.String()
				}
				children = append(children, child)
			}
		} else {
			isAlias := len(d.Variants) == 1 && d.Variants[0] != nil && d.Variants[0].Name != nil && d.Variants[0].Name.Value == d.Name.Value
			if !isAlias {
				for _, v := range d.Variants {
					if v == nil || v.Name == nil {
						continue
					}
					vSel := tokenRange(v.Name.Token)
					full = expandRange(full, vSel)
					child := map[string]interface{}{
						"name":           v.Name.Value,
						"kind":           22, // EnumMember
						"range":          wireRng(vSel),
						"selectionRange": wireRng(vSel),
					}
					if v.Payload != nil {
						child["detail"] = v.Payload.String()
					}
					children = append(children, child)
				}
			}
		}
		sym := map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           kind,
			"range":          wireRng(full),
			"selectionRange": wireRng(sel),
		}
		if len(children) > 0 {
			sym["children"] = children
		}
		return sym

	case *ast.InterfaceType:
		if d.Name == nil {
			return nil
		}
		sel := tokenRange(d.Name.Token)
		full := rangeFromTokens(d.Name.Token, d.EndToken)
		var children []map[string]interface{}
		for _, m := range d.Methods {
			if m == nil || m.Name == nil {
				continue
			}
			mSel := tokenRange(m.Name.Token)
			mRange := expandRange(mSel, tokenRange(m.Token))
			full = expandRange(full, mRange)
			child := map[string]interface{}{
				"name":           m.Name.Value,
				"kind":           6, // Method
				"range":          wireRng(mRange),
				"selectionRange": wireRng(mSel),
			}
			ret := ""
			if m.ReturnType != nil {
				ret = " -> " + m.ReturnType.String()
			}
			child["detail"] = fmt.Sprintf("(%s)%s", formatASTParams(m.Parameters), ret)
			children = append(children, child)
		}
		sym := map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           11, // Interface
			"range":          wireRng(full),
			"selectionRange": wireRng(sel),
		}
		if len(children) > 0 {
			sym["children"] = children
		}
		return sym

	case *ast.ProtocolDeclaration:
		if d.Name == nil {
			return nil
		}
		sel := tokenRange(d.Name.Token)
		full := rangeFromTokens(d.Name.Token, d.EndToken)
		var children []map[string]interface{}
		seenStates := map[string]bool{}
		addState := func(id *ast.Identifier, detail string) {
			if id == nil || id.Value == "" || seenStates[id.Value] {
				return
			}
			seenStates[id.Value] = true
			sSel := tokenRange(id.Token)
			full = expandRange(full, sSel)
			children = append(children, map[string]interface{}{
				"name":           id.Value,
				"kind":           22, // EnumMember
				"detail":         detail,
				"range":          wireRng(sSel),
				"selectionRange": wireRng(sSel),
			})
		}
		if d.Initial != nil {
			addState(d.Initial, "initial state")
		}
		for _, tr := range d.Transitions {
			if tr == nil {
				continue
			}
			addState(tr.From, "state")
			addState(tr.To, "state")
		}
		if d.Data != nil {
			for _, f := range d.Data.FieldOrder {
				fSel := tokenRange(f.Token)
				full = expandRange(full, fSel)
				child := map[string]interface{}{
					"name":           f.Name,
					"kind":           8, // Field
					"range":          wireRng(fSel),
					"selectionRange": wireRng(fSel),
				}
				if f.Value != nil {
					child["detail"] = f.Value.String()
				}
				children = append(children, child)
			}
		}
		for _, tr := range d.Transitions {
			if tr == nil || tr.Name == nil {
				continue
			}
			tSel := tokenRange(tr.Name.Token)
			tRange := tSel
			if tr.To != nil {
				tRange = expandRange(tRange, tokenRange(tr.To.Token))
			}
			full = expandRange(full, tRange)
			fromName, toName := "", ""
			if tr.From != nil {
				fromName = tr.From.Value
			}
			if tr.To != nil {
				toName = tr.To.Value
			}
			detail := fromName + " -> " + toName
			if tr.Param != nil && tr.Param.Name != nil && tr.Param.Type != nil {
				detail = fmt.Sprintf("(%s: %s) %s", tr.Param.Name.Value, tr.Param.Type.String(), detail)
			}
			children = append(children, map[string]interface{}{
				"name":           tr.Name.Value,
				"kind":           6, // Method (transition)
				"detail":         detail,
				"range":          wireRng(tRange),
				"selectionRange": wireRng(tSel),
			})
		}
		sym := map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           11, // Interface
			"detail":         "protocol",
			"range":          wireRng(full),
			"selectionRange": wireRng(sel),
		}
		if len(children) > 0 {
			sym["children"] = children
		}
		return sym

	case *ast.ModuleDeclaration:
		if d.Name == nil {
			return nil
		}
		sel := tokenRange(d.Name.Token)
		full := sel
		sym := map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           2, // Module
			"range":          wireRng(full),
			"selectionRange": wireRng(sel),
		}
		if d.Body != nil && len(d.Body.Statements) > 0 {
			children := documentSymbolsForStatements(d.Body.Statements)
			if len(children) > 0 {
				for _, child := range children {
					if cr, ok := child["range"].(wireRange); ok {
						full = expandRange(full, lsp.Range{
							Start: lsp.Position{Line: cr.Start.Line, Character: cr.Start.Character},
							End:   lsp.Position{Line: cr.End.Line, Character: cr.End.Character},
						})
					}
				}
				sym["range"] = wireRng(full)
				sym["children"] = children
			}
		}
		return sym

	case *ast.TagDeclaration:
		if d.Name == nil {
			return nil
		}
		sel := tokenRange(d.Name.Token)
		full := rangeFromTokens(d.Name.Token, d.EndToken)
		sym := map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           7, // Property
			"detail":         "tag",
			"range":          wireRng(full),
			"selectionRange": wireRng(sel),
		}
		if d.Schema != nil && len(d.Schema.FieldOrder) > 0 {
			var children []map[string]interface{}
			for _, f := range d.Schema.FieldOrder {
				fSel := tokenRange(f.Token)
				full = expandRange(full, fSel)
				child := map[string]interface{}{
					"name":           f.Name,
					"kind":           8, // Field
					"range":          wireRng(fSel),
					"selectionRange": wireRng(fSel),
				}
				if f.Value != nil {
					child["detail"] = f.Value.String()
				}
				children = append(children, child)
			}
			sym["range"] = wireRng(full)
			sym["children"] = children
		}
		return sym

	case *ast.LiteralsDeclaration:
		if d.Name == nil {
			return nil
		}
		sel := tokenRange(d.Name.Token)
		full := rangeFromTokens(d.Name.Token, d.EndToken)
		return map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           14, // Constant
			"detail":         "literals",
			"range":          wireRng(full),
			"selectionRange": wireRng(sel),
		}

	case *ast.ConcurrentDeclaration:
		if d.Name == nil {
			return nil
		}
		sel := tokenRange(d.Name.Token)
		full := rangeFromTokens(d.Name.Token, d.EndToken)
		return map[string]interface{}{
			"name":           d.Name.Value,
			"kind":           12, // Function
			"detail":         "concurrent",
			"range":          wireRng(full),
			"selectionRange": wireRng(sel),
		}
	}
	return nil
}

// ============================================================================
// 4. Improved Semantic Tokens (LE-14 / Finding 16)
// ============================================================================

// followedByCall reports whether the identifier at idx is directly invoked,
// including generic calls like `geo.larger[i32](a, 1)`.
func followedByCall(tokens []token.Token, idx int) bool {
	next := idx + 1
	if next >= len(tokens) {
		return false
	}
	if tokens[next].TokenKind == token.LPAREN {
		return true
	}
	if tokens[next].TokenKind != token.LBRACK {
		return false
	}
	depth := 0
	startLine := tokens[idx].Line
	for j := next; j < len(tokens); j++ {
		if tokens[j].Line != startLine {
			return false
		}
		switch tokens[j].TokenKind {
		case token.LBRACK:
			depth++
		case token.RBRACK:
			depth--
			if depth == 0 {
				return j+1 < len(tokens) && tokens[j+1].TokenKind == token.LPAREN
			}
		}
	}
	return false
}

func (s *Server) richSemanticTokens(path string) []uint32 {
	text, ok := s.document(path)
	if !ok {
		return []uint32{}
	}
	tokens := tokensOf(text)
	program := parseProgram(text)
	model := s.bestModelForFile(path)
	impMap := importsMap(program)
	lines := strings.Split(text, "\n")

	functions := map[string]bool{}
	types := map[string]bool{}
	namespaces := map[string]bool{}
	for _, decl := range declarations(program) {
		switch decl.kind {
		case 12, 6:
			functions[decl.name] = true
		case 10, 23, 11:
			types[decl.name] = true
		case 2:
			namespaces[decl.name] = true
		}
	}
	if program != nil {
		for _, stmt := range program.Statements {
			switch st := stmt.(type) {
			case *ast.ImportStatement:
				if st.Alias != nil {
					namespaces[st.Alias.Value] = true
				} else if st.Path != nil && len(st.Names) == 0 && !st.Open {
					namespaces[modules.LastSegment(st.Path.Value)] = true
				}
			case *ast.ProtocolDeclaration:
				if st.Name != nil {
					types[st.Name.Value] = true
				}
			}
		}
	}

	data := []uint32{}
	prevLine, prevStart := 0, 0
	for i, tok := range tokens {
		kind := -1
		switch {
		case tok.TokenKind.IsKeyword():
			kind = tokKeyword
		case tok.TokenKind == token.COMMENT:
			kind = tokComment
		case tok.TokenKind == token.STRING:
			kind = tokString
		case tok.TokenKind == token.INT || tok.TokenKind == token.FLOAT:
			kind = tokNumber
		case tok.TokenKind == token.IDENT:
			name := tok.Literal
			previousDot := i > 0 && tokens[i-1].TokenKind == token.DOT
			previousPackage := i > 0 && tokens[i-1].TokenKind == token.PACKAGE
			isCall := followedByCall(tokens, i)
			firstRune, _ := utf8.DecodeRuneInString(name)
			startsUpper := unicode.IsUpper(firstRune)

			switch {
			case previousPackage:
				kind = tokNamespace
			case previousDot:
				// Distinguish package members (`geo.make`, `geo.larger[i32](...)`, `geo.Point`),
				// variants (`.Line(3)`, `.Dot`, `Shape.Line`), methods, and fields.
				if i >= 2 && tokens[i-2].TokenKind == token.IDENT && namespaces[tokens[i-2].Literal] {
					switch {
					case isCall:
						kind = tokFunction
					case startsUpper:
						kind = tokType
					default:
						kind = tokProperty
						if imp, ok := impMap[tokens[i-2].Literal]; ok && imp.Path != nil && model != nil && model.TypeChecker != nil {
							if scheme, ok := model.TypeChecker.Env().Get(modules.Mangle(imp.Path.Value, name)); ok && scheme != nil {
								if _, isFn := scheme.Type.(*typechecker.FunctionType); isFn {
									kind = tokFunction
								}
							}
						}
					}
				} else if isBareVariantDot(tokens, i-1) && startsUpper {
					kind = tokEnumMember
				} else if i >= 2 && tokens[i-2].TokenKind == token.IDENT && startsUpper && func() bool {
					pr, _ := utf8.DecodeRuneInString(tokens[i-2].Literal)
					return unicode.IsUpper(pr)
				}() {
					kind = tokEnumMember
				} else if isCall {
					kind = tokFunction
				} else {
					kind = tokProperty
				}
			case contextualKeywords[name]:
				kind = tokKeyword
			case namespaces[name]:
				kind = tokNamespace
			case richBuiltinTypes[name]:
				kind = tokType
			case functions[name] || isCall:
				kind = tokFunction
			case types[name] || startsUpper:
				kind = tokType
			default:
				kind = tokVariable
			}
		case tok.TokenKind >= token.LCHEV && tok.TokenKind <= token.LOR && tok.TokenKind != token.COMMA && tok.TokenKind != token.DOT && tok.TokenKind != token.COLON && tok.TokenKind != token.SEMI:
			kind = tokOperator
		}
		if kind < 0 {
			continue
		}
		line, start := tok.Line-1, tok.Column-1
		length := tok.EndColumn - tok.Column
		if tok.EndLine != tok.Line {
			// Emit first line only, using pre-split lines in O(1).
			if line >= 0 && line < len(lines) {
				rawLine := strings.TrimSuffix(lines[line], "\r")
				length = lsp.UTF8ToUTF16Offset(rawLine, len(rawLine)) - start
			} else {
				length = 0
			}
		}
		if length <= 0 || line < prevLine || (line == prevLine && start < prevStart) {
			continue
		}
		deltaLine := line - prevLine
		deltaStart := start
		if deltaLine == 0 {
			deltaStart = start - prevStart
		}
		data = append(data, uint32(deltaLine), uint32(deltaStart), uint32(length), uint32(kind), 0)
		prevLine, prevStart = line, start
	}
	return data
}

// ============================================================================
// 5. Signature Help (`textDocument/signatureHelp`, LE-21)
// ============================================================================

func (s *Server) signatureHelp(path string, position lsp.Position) interface{} {
	text, ok := s.document(path)
	if !ok {
		return nil
	}
	tokens := tokensOf(text)

	// Find index of the last non-comment token strictly before cursor position.
	before := make([]token.Token, 0, len(tokens))
	for _, tok := range tokens {
		if tok.TokenKind == token.COMMENT {
			continue
		}
		tokStart := lsp.Position{Line: tok.Line - 1, Character: tok.Column - 1}
		if comparePos(tokStart, position) >= 0 {
			break
		}
		before = append(before, tok)
	}
	if len(before) == 0 {
		return nil
	}

	// Walk backwards to locate the innermost unclosed '(' and count commas at depth 0.
	openIdx := -1
	activeParam := 0
	depth := 0
	for i := len(before) - 1; i >= 0; i-- {
		switch before[i].TokenKind {
		case token.RPAREN, token.RBRACK, token.RBRACE:
			depth++
		case token.LPAREN:
			if depth == 0 {
				openIdx = i
				break
			}
			depth--
		case token.LBRACK:
			if depth > 0 {
				depth--
			}
		case token.LBRACE:
			if depth == 0 {
				return nil
			}
			depth--
		case token.COMMA:
			if depth == 0 {
				activeParam++
			}
		}
		if openIdx >= 0 {
			break
		}
	}
	if openIdx <= 0 {
		return nil
	}

	// Identify the callee immediately before '(' (skipping optional generic args `[...]`).
	calleeIdx := openIdx - 1
	if calleeIdx >= 0 && before[calleeIdx].TokenKind == token.RBRACK {
		if openBrack := matchingOpenToken(before, calleeIdx, token.LBRACK, token.RBRACK); openBrack >= 0 {
			calleeIdx = openBrack - 1
		}
	}
	if calleeIdx < 0 || before[calleeIdx].TokenKind != token.IDENT {
		return nil
	}

	program := parseProgram(text)
	model := s.bestModelForFile(path)
	impMap := importsMap(program)
	calleeName := before[calleeIdx].Literal

	sig, found := s.resolveSignatureInfo(path, text, program, model, before, calleeIdx, calleeName, impMap, position)
	if !found {
		return nil
	}
	return &wireSignatureHelp{
		Signatures:      []wireSignatureInformation{sig},
		ActiveSignature: 0,
		ActiveParameter: activeParam,
	}
}

func signatureInfoFromASTFunction(fn *ast.FunctionStatement, doc string) wireSignatureInformation {
	params := make([]wireParameterInformation, 0, len(fn.Parameters))
	paramLabels := make([]string, 0, len(fn.Parameters))
	for _, p := range fn.Parameters {
		if p == nil || p.Name == nil {
			continue
		}
		label := p.Name.Value
		if p.Type != nil {
			label += ": " + p.Type.String()
		}
		params = append(params, wireParameterInformation{Label: label})
		paramLabels = append(paramLabels, label)
	}
	typeParams := ""
	if len(fn.TypeParams) > 0 {
		tps := make([]string, 0, len(fn.TypeParams))
		for _, tp := range fn.TypeParams {
			if tp != nil && tp.Name != nil {
				tps = append(tps, tp.String())
			}
		}
		if len(tps) > 0 {
			typeParams = "[" + strings.Join(tps, ", ") + "]"
		}
	}
	ret := ""
	if fn.ReturnType != nil {
		ret = ": " + fn.ReturnType.String()
	} else if fn.Theorem {
		ret = ": Bool"
	}
	label := fmt.Sprintf("%s%s(%s)%s", fn.Name.Value, typeParams, strings.Join(paramLabels, ", "), ret)
	return wireSignatureInformation{
		Label:         label,
		Documentation: doc,
		Parameters:    params,
	}
}

func signatureInfoFromFunctionType(tc *typechecker.TypeChecker, name string, ft *typechecker.FunctionType, doc string) wireSignatureInformation {
	params := make([]wireParameterInformation, 0, len(ft.Parameters))
	paramLabels := make([]string, 0, len(ft.Parameters))
	for _, p := range ft.Parameters {
		label := formatCheckedType(tc, p)
		params = append(params, wireParameterInformation{Label: label})
		paramLabels = append(paramLabels, label)
	}
	ret := formatCheckedType(tc, ft.ReturnType)
	label := fmt.Sprintf("%s(%s) -> %s", name, strings.Join(paramLabels, ", "), ret)
	return wireSignatureInformation{
		Label:         label,
		Documentation: doc,
		Parameters:    params,
	}
}

func (s *Server) resolveSignatureInfo(path, text string, program *ast.Program, model *compiler.SemanticModel, tokens []token.Token, calleeIdx int, calleeName string, impMap map[string]*ast.ImportStatement, position lsp.Position) (wireSignatureInformation, bool) {
	dir := filepath.Dir(path)

	// Case 1: Qualified call or method or variant constructor (`x.foo(...)` or `.Line(...)`).
	if calleeIdx > 0 && tokens[calleeIdx-1].TokenKind == token.DOT {
		// 1a. Package-qualified call `alias.member(...)`.
		if calleeIdx >= 2 && tokens[calleeIdx-2].TokenKind == token.IDENT {
			if imp, isImp := impMap[tokens[calleeIdx-2].Literal]; isImp && imp.Path != nil {
				importPath := imp.Path.Value
				sources, _ := s.resolveImportSources(dir, importPath)
				if stmt, src, declTok, ok := findDeclarationInSources(sources, calleeName, true); ok {
					if fn, isFn := stmt.(*ast.FunctionStatement); isFn {
						return signatureInfoFromASTFunction(fn, docCommentBefore(src.Text, declTok.Line)), true
					}
				}
				if model != nil && model.TypeChecker != nil {
					if scheme, ok := model.TypeChecker.Env().Get(modules.Mangle(importPath, calleeName)); ok && scheme != nil {
						if ft, isFn := scheme.Type.(*typechecker.FunctionType); isFn {
							return signatureInfoFromFunctionType(model.TypeChecker, calleeName, ft, ""), true
						}
					}
				}
				return wireSignatureInformation{}, false
			}
		}

		// 1b. Bare variant constructor `.Line(...)`.
		firstRune, _ := utf8.DecodeRuneInString(calleeName)
		if isBareVariantDot(tokens, calleeIdx-1) && unicode.IsUpper(firstRune) {
			if adt, v, src, ok := findVariantInSources(s.packageSourceFiles(path, text, program), "", calleeName); ok && v.Payload != nil {
				payload := v.Payload.String()
				return wireSignatureInformation{
					Label:         fmt.Sprintf("%s::%s(%s)", adt.Name.Value, calleeName, payload),
					Documentation: docCommentBefore(src.Text, adt.Name.Token.Line),
					Parameters:    []wireParameterInformation{{Label: payload}},
				}, true
			}
			for _, imp := range impMap {
				if imp == nil || imp.Path == nil {
					continue
				}
				sources, _ := s.resolveImportSources(dir, imp.Path.Value)
				if adt, v, src, ok := findVariantInSources(sources, "", calleeName); ok && adt.Exported && !adt.Opaque && v.Payload != nil {
					payload := v.Payload.String()
					return wireSignatureInformation{
						Label:         fmt.Sprintf("%s.%s::%s(%s)", imp.Path.Value, adt.Name.Value, calleeName, payload),
						Documentation: docCommentBefore(src.Text, adt.Name.Token.Line),
						Parameters:    []wireParameterInformation{{Label: payload}},
					}, true
				}
			}
		}

		// 1c. Method call `recv.method(...)`.
		recvPkg, recvType, _ := s.resolveReceiverRecordType(path, text, program, model, tokens, calleeIdx-1, position)
		if recvType != "" {
			var sources []packageSourceFile
			if recvPkg != "" {
				sources, _ = s.resolveImportSources(dir, recvPkg)
			} else {
				sources = s.packageSourceFiles(path, text, program)
			}
			if fn, src, ok := findMethodInSources(sources, recvType, calleeName); ok {
				return signatureInfoFromASTFunction(fn, docCommentBefore(src.Text, fn.Name.Token.Line)), true
			}
		}
		return wireSignatureInformation{}, false
	}

	// Case 2: Unqualified call — local function variable / parameter first.
	if fn := enclosingFunction(program, position.Line+1); fn != nil {
		if typ := checkedLocalType(model, path, fn, calleeName, position.Line+1); typ != nil {
			if ft, isFn := typ.(*typechecker.FunctionType); isFn {
				return signatureInfoFromFunctionType(model.TypeChecker, calleeName, ft, ""), true
			}
		}
	}

	// Case 3: Function declared in the current package.
	pkgSources := s.packageSourceFiles(path, text, program)
	if stmt, src, declTok, ok := findDeclarationInSources(pkgSources, calleeName, false); ok {
		if fn, isFn := stmt.(*ast.FunctionStatement); isFn {
			return signatureInfoFromASTFunction(fn, docCommentBefore(src.Text, declTok.Line)), true
		}
	}

	// Case 4: Selective / open imports.
	if selPath, ok := selectiveImportsMap(program)[calleeName]; ok {
		sources, _ := s.resolveImportSources(dir, selPath)
		if stmt, src, declTok, found := findDeclarationInSources(sources, calleeName, true); found {
			if fn, isFn := stmt.(*ast.FunctionStatement); isFn {
				return signatureInfoFromASTFunction(fn, docCommentBefore(src.Text, declTok.Line)), true
			}
		}
	}
	for _, openPath := range openImportsList(program) {
		sources, _ := s.resolveImportSources(dir, openPath)
		if stmt, src, declTok, found := findDeclarationInSources(sources, calleeName, true); found {
			if fn, isFn := stmt.(*ast.FunctionStatement); isFn {
				return signatureInfoFromASTFunction(fn, docCommentBefore(src.Text, declTok.Line)), true
			}
		}
	}

	// Case 5: Prelude / stdlib function in checked model.
	if model != nil && model.TypeChecker != nil {
		if scheme, ok := model.TypeChecker.Env().Get(calleeName); ok && scheme != nil {
			if ft, isFn := scheme.Type.(*typechecker.FunctionType); isFn {
				return signatureInfoFromFunctionType(model.TypeChecker, calleeName, ft, ""), true
			}
		}
	}

	return wireSignatureInformation{}, false
}

// ============================================================================
// 6. References (`textDocument/references`, LE-21)
// ============================================================================

type tokPosKey struct {
	line int
	col  int
}

// collectRecordFieldLabels records the source positions of record-literal field
// keys (`Point { x: 1 }`) so references do not confuse field keys with variables.
func collectRecordFieldLabels(program *ast.Program) map[tokPosKey]bool {
	labels := map[tokPosKey]bool{}
	if program == nil {
		return labels
	}
	var walkStmt func(ast.Statement)
	var walkExpr func(ast.Expression)

	walkStmt = func(stmt ast.Statement) {
		if stmt == nil {
			return
		}
		switch s := stmt.(type) {
		case *ast.FunctionStatement:
			walkExpr(s.Body)
		case *ast.VariableDeclaration:
			walkExpr(s.Value)
		case *ast.ADTType:
			for _, v := range s.Variants {
				if v != nil {
					walkExpr(v.Literal)
				}
			}
		case *ast.BlockStatement:
			for _, inner := range s.Statements {
				walkStmt(inner)
			}
		case *ast.WhileStatement:
			walkExpr(s.Condition)
			if s.Body != nil {
				walkStmt(s.Body)
			}
		case *ast.IfStatement:
			walkExpr(s.Condition)
			if s.Consequence != nil {
				walkStmt(s.Consequence)
			}
			if s.Alternative != nil {
				walkStmt(s.Alternative)
			}
		case *ast.UnsafeBlock:
			if s.Body != nil {
				walkStmt(s.Body)
			}
		case *ast.DeferStatement:
			walkStmt(s.Body)
		case *ast.ReturnStatement:
			walkExpr(s.Value)
		case *ast.AssignmentStatement:
			walkExpr(s.Value)
		case *ast.IndexAssignmentStatement:
			walkExpr(s.Value)
		case *ast.ExpressionStatement:
			walkExpr(s.Expression)
		case *ast.ModuleDeclaration:
			if s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		}
	}

	walkExpr = func(expr ast.Expression) {
		if expr == nil {
			return
		}
		switch e := expr.(type) {
		case *ast.RecordLiteral:
			for _, f := range e.FieldOrder {
				labels[tokPosKey{line: f.Token.Line, col: f.Token.Column}] = true
				walkExpr(f.Value)
			}
		case *ast.BlockExpression:
			if e.Block != nil {
				walkStmt(e.Block)
			}
		case *ast.MatchExpression:
			walkExpr(e.Scrutinee)
			for _, arm := range e.Arms {
				if arm != nil {
					walkExpr(arm.Body)
				}
			}
		case *ast.FunctionLiteral:
			if e.Body != nil {
				walkStmt(e.Body)
			}
		case *ast.InvocationExpression:
			walkExpr(e.Function)
			for _, arg := range e.Arguments {
				walkExpr(arg)
			}
		case *ast.InfixExpression:
			walkExpr(e.Left)
			walkExpr(e.Right)
		case *ast.PrefixExpression:
			walkExpr(e.Right)
		case *ast.IndexExpression:
			walkExpr(e.Left)
			walkExpr(e.Index)
		case *ast.SliceExpression:
			walkExpr(e.Seq)
			walkExpr(e.Low)
			walkExpr(e.High)
		case *ast.ArrayLiteral:
			for _, el := range e.Elements {
				walkExpr(el)
			}
		case *ast.VariantExpression:
			walkExpr(e.Payload)
		case *ast.TryExpression:
			walkExpr(e.Operand)
		}
	}

	for _, stmt := range program.Statements {
		walkStmt(stmt)
	}
	return labels
}

// localDeclarationTokenInFunction reports whether name is declared locally
// (parameter, receiver, local variable, or match pattern binding) inside fn,
// returning its declaration token.
func localDeclarationTokenInFunction(fn *ast.FunctionStatement, name string) (token.Token, bool) {
	if fn == nil {
		return token.Token{}, false
	}
	if fn.Receiver != nil && fn.Receiver.Name != nil && fn.Receiver.Name.Value == name {
		return fn.Receiver.Name.Token, true
	}
	for _, p := range fn.Parameters {
		if p != nil && p.Name != nil && p.Name.Value == name {
			return p.Name.Token, true
		}
	}
	var foundTok token.Token
	found := false
	walkAllDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
		if !found && decl != nil && decl.Name != nil && decl.Name.Value == name {
			foundTok = decl.Name.Token
			found = true
		}
	})
	if found {
		return foundTok, true
	}
	walkPatternBindings(fn.Body, func(ident *ast.Identifier, _ *ast.VariantPattern, _ *ast.MatchExpression) {
		if !found && ident.Value == name {
			foundTok = ident.Token
			found = true
		}
	})
	return foundTok, found
}

func (s *Server) references(path string, position lsp.Position, includeDeclaration bool) []wireLocation {
	text, ok := s.document(path)
	if !ok {
		return []wireLocation{}
	}
	tokens := tokensOf(text)
	tok, index, found := identifierAt(tokens, position)
	if !found {
		return []wireLocation{}
	}

	name := tok.Literal
	program := parseProgram(text)
	impMap := importsMap(program)
	pkgSources := s.packageSourceFiles(path, text, program)
	out := []wireLocation{}

	// Case 1: Member / variant / field after `.`.
	if index > 0 && tokens[index-1].TokenKind == token.DOT {
		// 1a. Qualified import member `alias.member`.
		if index >= 2 && tokens[index-2].TokenKind == token.IDENT {
			if imp, isImp := impMap[tokens[index-2].Literal]; isImp && imp.Path != nil {
				targetImportPath := imp.Path.Value
				for _, src := range pkgSources {
					srcImps := importsMap(src.Program)
					srcTokens := tokensOf(src.Text)
					for i := 2; i < len(srcTokens); i++ {
						if srcTokens[i].TokenKind != token.IDENT || srcTokens[i].Literal != name {
							continue
						}
						if srcTokens[i-1].TokenKind != token.DOT || srcTokens[i-2].TokenKind != token.IDENT {
							continue
						}
						if si, ok := srcImps[srcTokens[i-2].Literal]; ok && si.Path != nil && si.Path.Value == targetImportPath {
							out = append(out, wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(srcTokens[i]))})
						}
					}
				}
				return sortAndDedupLocations(out)
			}
		}

		// 1b. Bare variant `.Variant` or field `.field`.
		firstRune, _ := utf8.DecodeRuneInString(name)
		isVariant := isBareVariantDot(tokens, index-1) && unicode.IsUpper(firstRune)
		for _, src := range pkgSources {
			srcTokens := tokensOf(src.Text)
			for i := 1; i < len(srcTokens); i++ {
				if srcTokens[i].TokenKind != token.IDENT || srcTokens[i].Literal != name {
					continue
				}
				if srcTokens[i-1].TokenKind != token.DOT {
					continue
				}
				if isVariant && !isBareVariantDot(srcTokens, i-1) {
					continue
				}
				out = append(out, wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(srcTokens[i]))})
			}
			if includeDeclaration {
				if isVariant {
					if _, v, vSrc, ok := findVariantInSources([]packageSourceFile{src}, "", name); ok && v.Name != nil {
						out = append(out, wireLocation{URI: s.uriFor(vSrc.Path), Range: wireRng(tokenRange(v.Name.Token))})
					}
				} else {
					if field, fSrc, ok := findStructFieldInSources([]packageSourceFile{src}, "", name); ok {
						out = append(out, wireLocation{URI: s.uriFor(fSrc.Path), Range: wireRng(tokenRange(field.Token))})
					}
				}
			}
		}
		return sortAndDedupLocations(out)
	}

	// Case 2: Local variable / parameter / receiver / pattern binding inside enclosing function.
	if fn := enclosingFunction(program, position.Line+1); fn != nil && (fn.Name == nil || !sameTokenPos(tok, fn.Name.Token)) {
		if declTok, isLocal := localDeclarationTokenInFunction(fn, name); isLocal {
			fieldLabels := collectRecordFieldLabels(program)
			startLine := fn.Token.Line
			if fn.Name != nil && fn.Name.Token.Line < startLine {
				startLine = fn.Name.Token.Line
			}
			endLine := fn.EndToken.Line
			if endLine == 0 {
				endLine = startLine
			}
			for i, t := range tokens {
				if t.TokenKind != token.IDENT || t.Literal != name {
					continue
				}
				if t.Line < startLine || t.Line > endLine {
					continue
				}
				if i > 0 && tokens[i-1].TokenKind == token.DOT {
					continue
				}
				if fieldLabels[tokPosKey{line: t.Line, col: t.Column}] {
					continue
				}
				if !includeDeclaration && sameTokenPos(t, declTok) {
					continue
				}
				out = append(out, wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(t))})
			}
			return sortAndDedupLocations(out)
		}
	}

	// Case 3: Import alias (file-scoped).
	if imp, isImp := impMap[name]; isImp {
		var impDeclTok token.Token
		if imp.Alias != nil {
			impDeclTok = imp.Alias.Token
		} else {
			impDeclTok = imp.Token
		}
		fieldLabels := collectRecordFieldLabels(program)
		for i, t := range tokens {
			if t.TokenKind != token.IDENT || t.Literal != name {
				continue
			}
			if i > 0 && tokens[i-1].TokenKind == token.DOT {
				continue
			}
			if fieldLabels[tokPosKey{line: t.Line, col: t.Column}] {
				continue
			}
			if fn := enclosingFunction(program, t.Line); fn != nil {
				if _, shadowed := localDeclarationTokenInFunction(fn, name); shadowed {
					continue
				}
			}
			if !includeDeclaration && sameTokenPos(t, impDeclTok) {
				continue
			}
			out = append(out, wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(t))})
		}
		return sortAndDedupLocations(out)
	}

	// Case 4: Top-level declaration across the entire current package.
	_, declSrc, declTok, hasDecl := findDeclarationInSources(pkgSources, name, false)
	for _, src := range pkgSources {
		srcTokens := tokensOf(src.Text)
		fieldLabels := collectRecordFieldLabels(src.Program)
		for i, t := range srcTokens {
			if t.TokenKind != token.IDENT || t.Literal != name {
				continue
			}
			// Skip member/field/variant accesses and package clauses.
			if i > 0 && (srcTokens[i-1].TokenKind == token.DOT || srcTokens[i-1].TokenKind == token.PACKAGE) {
				continue
			}
			if fieldLabels[tokPosKey{line: t.Line, col: t.Column}] {
				continue
			}
			// Skip occurrences inside a function that shadows `name` locally.
			if fn := enclosingFunction(src.Program, t.Line); fn != nil {
				// Don't skip the function's own name token on its header line.
				if fn.Name == nil || !sameTokenPos(t, fn.Name.Token) {
					if _, shadowed := localDeclarationTokenInFunction(fn, name); shadowed {
						continue
					}
				}
			}
			if !includeDeclaration && hasDecl && sameFilePath(src.Path, declSrc.Path) && sameTokenPos(t, declTok) {
				continue
			}
			out = append(out, wireLocation{URI: s.uriFor(src.Path), Range: wireRng(tokenRange(t))})
		}
	}

	return sortAndDedupLocations(out)
}

func sortAndDedupLocations(locs []wireLocation) []wireLocation {
	if len(locs) == 0 {
		return []wireLocation{}
	}
	sort.Slice(locs, func(i, j int) bool {
		if locs[i].URI != locs[j].URI {
			return locs[i].URI < locs[j].URI
		}
		if locs[i].Range.Start.Line != locs[j].Range.Start.Line {
			return locs[i].Range.Start.Line < locs[j].Range.Start.Line
		}
		return locs[i].Range.Start.Character < locs[j].Range.Start.Character
	})
	out := locs[:0]
	for _, loc := range locs {
		if len(out) > 0 && out[len(out)-1] == loc {
			continue
		}
		out = append(out, loc)
	}
	return out
}
