package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"reflect"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lsp/server"
	"github.com/SCKelemen/oak/token"
)

type vscodePackageManifest struct {
	Name         string  `json:"name"`
	DisplayName  string  `json:"displayName"`
	Description  string  `json:"description"`
	Version      string  `json:"version"`
	Publisher    string  `json:"publisher"`
	License      *string `json:"license"`
	Main         string  `json:"main"`
	Capabilities struct {
		UntrustedWorkspaces struct {
			Supported                string   `json:"supported"`
			RestrictedConfigurations []string `json:"restrictedConfigurations"`
		} `json:"untrustedWorkspaces"`
	} `json:"capabilities"`
	Contributes struct {
		Languages []struct {
			ID            string   `json:"id"`
			Extensions    []string `json:"extensions"`
			Filenames     []string `json:"filenames"`
			Configuration string   `json:"configuration"`
		} `json:"languages"`
		Grammars []struct {
			Language  string `json:"language"`
			ScopeName string `json:"scopeName"`
			Path      string `json:"path"`
		} `json:"grammars"`
		Commands []struct {
			Command string `json:"command"`
			Title   string `json:"title"`
		} `json:"commands"`
		Configuration struct {
			Properties map[string]struct {
				Type  string   `json:"type"`
				Scope string   `json:"scope"`
				Enum  []string `json:"enum"`
			} `json:"properties"`
		} `json:"configuration"`
		SemanticTokenScopes []struct {
			Language string              `json:"language"`
			Scopes   map[string][]string `json:"scopes"`
		} `json:"semanticTokenScopes"`
	} `json:"contributes"`
}

func loadVSCodeManifest(t *testing.T) (string, vscodePackageManifest) {
	t.Helper()
	base := filepath.Join("editors", "vscode")
	rawPkg, err := os.ReadFile(filepath.Join(base, "package.json"))
	if err != nil {
		t.Fatal(err)
	}
	var pkg vscodePackageManifest
	if err := json.Unmarshal(rawPkg, &pkg); err != nil {
		t.Fatalf("package.json invalid JSON: %v", err)
	}
	return base, pkg
}

// lsp-editors LE-01, LE-12, LE-14, LE-15: validate VS Code extension manifest,
// security settings (machine-overridable serverPath, untrustedWorkspaces),
// separate language IDs for oak.mod / .oakasm, language configurations,
// TextMate grammar structure + regexes + keyword coverage, and .vscodeignore.
func TestVSCodeExtensionManifestAndGrammars(t *testing.T) {
	base, pkg := loadVSCodeManifest(t)

	if pkg.License != nil {
		t.Fatalf("package.json must omit license (project policy), got %q", *pkg.License)
	}
	if got := pkg.Contributes.Configuration.Properties["oak.serverPath"].Scope; got != "machine-overridable" {
		t.Fatalf("oak.serverPath scope = %q, want machine-overridable", got)
	}
	if pkg.Capabilities.UntrustedWorkspaces.Supported != "limited" {
		t.Fatalf("untrustedWorkspaces.supported = %q, want limited", pkg.Capabilities.UntrustedWorkspaces.Supported)
	}
	hasRestrictedServerPath := false
	for _, k := range pkg.Capabilities.UntrustedWorkspaces.RestrictedConfigurations {
		if k == "oak.serverPath" {
			hasRestrictedServerPath = true
		}
	}
	if !hasRestrictedServerPath {
		t.Fatalf("untrustedWorkspaces.restrictedConfigurations = %v, must include oak.serverPath", pkg.Capabilities.UntrustedWorkspaces.RestrictedConfigurations)
	}

	langIDs := map[string]bool{}
	configFiles := map[string]bool{}
	for _, lang := range pkg.Contributes.Languages {
		langIDs[lang.ID] = true
		if lang.ID == "oak" {
			for _, f := range lang.Filenames {
				if f == "oak.mod" {
					t.Fatalf("oak.mod must use its own language id (oak-mod), not oak")
				}
			}
		}
		if lang.Configuration == "" {
			t.Fatalf("language %q missing configuration path in package.json", lang.ID)
		}
		configFiles[filepath.Clean(lang.Configuration)] = true
	}
	for _, want := range []string{"oak", "oak-mod", "oak-asm"} {
		if !langIDs[want] {
			t.Fatalf("missing language id %q in package.json", want)
		}
	}

	// Validate every language-configuration JSON referenced by package.json
	// (plus any additional *language-configuration.json files on disk).
	matches, err := filepath.Glob(filepath.Join(base, "*language-configuration.json"))
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range matches {
		rel, err := filepath.Rel(base, m)
		if err != nil {
			t.Fatal(err)
		}
		configFiles[filepath.Clean(rel)] = true
	}
	for cfgRel := range configFiles {
		validateLanguageConfigurationFile(t, filepath.Join(base, cfgRel))
	}

	// Verify exact bijection between syntaxes/*.tmLanguage.json on disk and
	// contributes.grammars in package.json, and validate every grammar's JSON,
	// repository includes, regex patterns, and capture group indices.
	diskGrammars := map[string]bool{}
	entries, err := os.ReadDir(filepath.Join(base, "syntaxes"))
	if err != nil {
		t.Fatal(err)
	}
	for _, entry := range entries {
		if !entry.IsDir() && strings.HasSuffix(entry.Name(), ".tmLanguage.json") {
			diskGrammars[path.Join("syntaxes", entry.Name())] = true
		}
	}
	manifestGrammars := map[string]bool{}
	for _, g := range pkg.Contributes.Grammars {
		norm := path.Clean(filepath.ToSlash(g.Path))
		manifestGrammars[norm] = true
		data, err := os.ReadFile(filepath.Join(base, filepath.FromSlash(norm)))
		if err != nil {
			t.Fatalf("grammar %s unreadable: %v", g.Path, err)
		}
		var doc map[string]any
		if err := json.Unmarshal(data, &doc); err != nil {
			t.Fatalf("grammar %s invalid JSON: %v", g.Path, err)
		}
		if got, _ := doc["scopeName"].(string); got != g.ScopeName {
			t.Fatalf("grammar %s scopeName = %q, want %q", g.Path, got, g.ScopeName)
		}
		validateTextMateGrammar(t, norm, doc)
	}
	for onDisk := range diskGrammars {
		if !manifestGrammars[onDisk] {
			t.Errorf("grammar file %s on disk is not referenced in package.json", onDisk)
		}
	}
	for inManifest := range manifestGrammars {
		if !diskGrammars[inManifest] {
			t.Errorf("grammar %s in package.json is missing from syntaxes/", inManifest)
		}
	}

	// Every reserved keyword from token.Keywords() must appear in oak.tmLanguage.json.
	tmRaw, err := os.ReadFile(filepath.Join(base, "syntaxes", "oak.tmLanguage.json"))
	if err != nil {
		t.Fatal(err)
	}
	tmText := string(tmRaw)
	for _, kw := range token.Keywords() {
		if !containsWholeWord(tmText, kw) {
			t.Errorf("reserved keyword %q from token.Keywords() missing from oak.tmLanguage.json", kw)
		}
	}
	for _, extra := range []string{"theorem", "protocol", "forall", "exists", "f8e4m3", "f8e5m2", "u128", "ptr", "string"} {
		if !containsWholeWord(tmText, extra) {
			t.Errorf("language word/type %q missing from oak.tmLanguage.json", extra)
		}
	}

	// extension.js must not push client.start() directly into subscriptions.
	extRaw, err := os.ReadFile(filepath.Join(base, filepath.FromSlash(pkg.Main)))
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(extRaw), "subscriptions.push(client.start())") {
		t.Fatal("extension.js must not push client.start() Promise directly as a Disposable")
	}

	// .vscodeignore must exist, exclude dev/test artifacts, and not strip
	// unbundled runtime dependencies under node_modules/**.
	ignoreRaw, err := os.ReadFile(filepath.Join(base, ".vscodeignore"))
	if err != nil {
		t.Fatalf(".vscodeignore unreadable: %v", err)
	}
	ignoreSet := map[string]bool{}
	for _, line := range strings.Split(string(ignoreRaw), "\n") {
		trimmed := strings.TrimSpace(line)
		if trimmed != "" && !strings.HasPrefix(trimmed, "#") {
			ignoreSet[trimmed] = true
		}
	}
	for _, want := range []string{"test/**", "scripts/**", "**/*.vsix"} {
		if !ignoreSet[want] {
			t.Errorf(".vscodeignore missing %q", want)
		}
	}
	if ignoreSet["node_modules/**"] {
		t.Errorf(".vscodeignore must not exclude node_modules/** while src/extension.js is unbundled")
	}
}

// TestVSCodeExtensionCommandsMatchJSAndLSP cross-checks package.json commands
// and semanticTokenScopes against editors/vscode/src/extension.js AND the live
// capabilities advertised by lsp/server during an initialize handshake.
func TestVSCodeExtensionCommandsMatchJSAndLSP(t *testing.T) {
	base, pkg := loadVSCodeManifest(t)

	extRaw, err := os.ReadFile(filepath.Join(base, filepath.FromSlash(pkg.Main)))
	if err != nil {
		t.Fatal(err)
	}
	extText := string(extRaw)

	manifestCmds := map[string]bool{}
	for _, c := range pkg.Contributes.Commands {
		if c.Command == "" || c.Title == "" {
			t.Fatalf("package.json command entry missing command or title: %+v", c)
		}
		manifestCmds[c.Command] = true
	}

	regRe := regexp.MustCompile(`registerCommand\(\s*["']([^"']+)["']`)
	registeredCmds := map[string]bool{}
	for _, m := range regRe.FindAllStringSubmatch(extText, -1) {
		registeredCmds[m[1]] = true
	}
	if !reflect.DeepEqual(sortedKeys(manifestCmds), sortedKeys(registeredCmds)) {
		t.Fatalf("package.json commands %v != extension.js registerCommand %v", sortedKeys(manifestCmds), sortedKeys(registeredCmds))
	}

	serverCmds, serverTokenTypes := lspInitializeCapabilities(t)
	for _, want := range []string{"oak.proveFile", "oak.proveTheorem"} {
		if !serverCmds[want] {
			t.Fatalf("lsp/server executeCommandProvider.commands = %v, missing %q", sortedKeys(serverCmds), want)
		}
	}

	// Client-side registerCommand entries must not collide with commands
	// dynamically registered by vscode-languageclient from the LSP server.
	for cmd := range registeredCmds {
		if serverCmds[cmd] {
			t.Errorf("command %q is registered by both extension.js and lsp/server (causes duplicate-command error in VS Code)", cmd)
		}
	}

	// Every executeCommand("oak...") call in extension.js must target a command
	// provided by either lsp/server or package.json.
	execRe := regexp.MustCompile(`executeCommand\(\s*["']([^"']+)["']`)
	executed := execRe.FindAllStringSubmatch(extText, -1)
	if len(executed) == 0 {
		t.Fatalf("expected extension.js to invoke at least one LSP command via executeCommand")
	}
	for _, m := range executed {
		cmd := m[1]
		if !serverCmds[cmd] && !manifestCmds[cmd] {
			t.Errorf("extension.js executes unknown command %q (neither in lsp/server %v nor package.json %v)", cmd, sortedKeys(serverCmds), sortedKeys(manifestCmds))
		}
	}

	// Every semantic token type customized in package.json must be in lsp/server's legend.
	for _, entry := range pkg.Contributes.SemanticTokenScopes {
		for tokenType := range entry.Scopes {
			if !serverTokenTypes[tokenType] {
				t.Errorf("package.json semanticTokenScopes references %q, not in lsp/server legend %v", tokenType, sortedKeys(serverTokenTypes))
			}
		}
	}
}

// TestVSCodeExtensionREADMEDocumentsManifestWithZeroDrift verifies that
// editors/vscode/README.md documents every setting (including scope and enum
// values) and command in package.json and contains no stale `oak.*` settings
// or commands.
func TestVSCodeExtensionREADMEDocumentsManifestWithZeroDrift(t *testing.T) {
	base, pkg := loadVSCodeManifest(t)
	readmeRaw, err := os.ReadFile(filepath.Join(base, "README.md"))
	if err != nil {
		t.Fatal(err)
	}
	readme := string(readmeRaw)

	knownOakIDs := map[string]bool{}
	for key, schema := range pkg.Contributes.Configuration.Properties {
		knownOakIDs[key] = true
		if !strings.Contains(readme, "`"+key+"`") {
			t.Errorf("editors/vscode/README.md does not document setting `%s` from package.json", key)
		}
		if schema.Scope != "" && !strings.Contains(readme, schema.Scope) {
			t.Errorf("editors/vscode/README.md does not document scope %q for `%s`", schema.Scope, key)
		}
		for _, val := range schema.Enum {
			if !strings.Contains(readme, `"`+val+`"`) {
				t.Errorf("editors/vscode/README.md does not document enum value %q for `%s`", val, key)
			}
		}
	}
	for _, cmd := range pkg.Contributes.Commands {
		knownOakIDs[cmd.Command] = true
		if !strings.Contains(readme, "`"+cmd.Command+"`") {
			t.Errorf("editors/vscode/README.md does not document command `%s` from package.json", cmd.Command)
		}
	}
	serverCmds, _ := lspInitializeCapabilities(t)
	for cmd := range serverCmds {
		knownOakIDs[cmd] = true
	}

	oakIDRe := regexp.MustCompile("`(oak\\.[A-Za-z0-9_.-]+)`")
	for _, m := range oakIDRe.FindAllStringSubmatch(readme, -1) {
		id := m[1]
		if id == "oak.mod" {
			continue
		}
		if !knownOakIDs[id] {
			t.Errorf("editors/vscode/README.md references unknown Oak setting/command `%s` (not in package.json or lsp/server)", id)
		}
	}
}

// TestVSCodeExtensionNodeSyntaxVerifyAndUnitTests checks every JS file under
// editors/vscode/ with `node --check`, runs the offline verification script
// `editors/vscode/scripts/verify.js`, and runs the mock-vscode unit tests via
// `node --test`. Skips cleanly when `node` is not on PATH.
func TestVSCodeExtensionNodeSyntaxVerifyAndUnitTests(t *testing.T) {
	nodeBin, err := exec.LookPath("node")
	if err != nil {
		t.Skip("node not on PATH; skipping VS Code extension JS syntax and unit tests")
	}
	base := filepath.Join("editors", "vscode")

	var jsFiles []string
	for _, dir := range []string{"src", "scripts", "test"} {
		entries, err := os.ReadDir(filepath.Join(base, dir))
		if err != nil {
			t.Fatal(err)
		}
		for _, entry := range entries {
			if !entry.IsDir() && strings.HasSuffix(entry.Name(), ".js") {
				jsFiles = append(jsFiles, filepath.Join(base, dir, entry.Name()))
			}
		}
	}
	if len(jsFiles) == 0 {
		t.Fatal("expected JS files under editors/vscode/{src,scripts,test}")
	}
	for _, file := range jsFiles {
		cmd := exec.Command(nodeBin, "--check", file)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("node --check %s failed: %v\n%s", file, err, out)
		}
	}

	verifyCmd := exec.Command(nodeBin, filepath.Join(base, "scripts", "verify.js"))
	if out, err := verifyCmd.CombinedOutput(); err != nil {
		t.Fatalf("editors/vscode/scripts/verify.js failed: %v\n%s", err, out)
	}

	testCmd := exec.Command(nodeBin, "--test", filepath.Join(base, "test", "extension.test.js"))
	if out, err := testCmd.CombinedOutput(); err != nil {
		t.Fatalf("node --test editors/vscode/test/extension.test.js failed: %v\n%s", err, out)
	}
}

func validateLanguageConfigurationFile(t *testing.T, filePath string) {
	t.Helper()
	raw, err := os.ReadFile(filePath)
	if err != nil {
		t.Fatalf("%s unreadable: %v", filePath, err)
	}
	var cfg struct {
		Comments struct {
			LineComment  string   `json:"lineComment"`
			BlockComment []string `json:"blockComment"`
		} `json:"comments"`
		Brackets         [][]string `json:"brackets"`
		SurroundingPairs [][]string `json:"surroundingPairs"`
		AutoClosingPairs []struct {
			Open  string `json:"open"`
			Close string `json:"close"`
		} `json:"autoClosingPairs"`
		IndentationRules struct {
			IncreaseIndentPattern string `json:"increaseIndentPattern"`
			DecreaseIndentPattern string `json:"decreaseIndentPattern"`
		} `json:"indentationRules"`
	}
	if err := json.Unmarshal(raw, &cfg); err != nil {
		t.Fatalf("%s invalid JSON: %v", filePath, err)
	}
	if cfg.Comments.LineComment != "//" {
		t.Fatalf("%s lineComment = %q, want //", filePath, cfg.Comments.LineComment)
	}
	if len(cfg.Comments.BlockComment) != 2 || cfg.Comments.BlockComment[0] != "/*" || cfg.Comments.BlockComment[1] != "*/" {
		t.Fatalf("%s missing blockComment /* */: %+v", filePath, cfg.Comments)
	}
	for label, pairs := range map[string][][]string{"brackets": cfg.Brackets, "surroundingPairs": cfg.SurroundingPairs} {
		if len(pairs) == 0 {
			t.Fatalf("%s missing %s", filePath, label)
		}
		for i, pair := range pairs {
			if len(pair) != 2 || pair[0] == "" || pair[1] == "" {
				t.Fatalf("%s %s[%d] invalid pair %v", filePath, label, i, pair)
			}
		}
	}
	if len(cfg.AutoClosingPairs) == 0 {
		t.Fatalf("%s missing autoClosingPairs", filePath)
	}
	for i, pair := range cfg.AutoClosingPairs {
		if pair.Open == "" || pair.Close == "" {
			t.Fatalf("%s autoClosingPairs[%d] invalid entry %+v", filePath, i, pair)
		}
	}
	for name, pat := range map[string]string{
		"increaseIndentPattern": cfg.IndentationRules.IncreaseIndentPattern,
		"decreaseIndentPattern": cfg.IndentationRules.DecreaseIndentPattern,
	} {
		if pat != "" {
			if err := validateTextMateRegex(pat); err != nil {
				t.Errorf("%s indentationRules.%s invalid regex %q: %v", filePath, name, pat, err)
			}
		}
	}
}

func validateTextMateGrammar(t *testing.T, name string, doc map[string]any) {
	t.Helper()
	repoKeys := map[string]bool{}
	if repo, ok := doc["repository"].(map[string]any); ok {
		for k := range repo {
			repoKeys[k] = true
		}
		for k, rule := range repo {
			validateTextMateNode(t, name+".repository."+k, rule, repoKeys)
		}
	}
	patterns, ok := doc["patterns"].([]any)
	if !ok || len(patterns) == 0 {
		t.Fatalf("%s: missing or empty top-level patterns array", name)
	}
	validateTextMateNode(t, name+".patterns", patterns, repoKeys)
}

func validateTextMateNode(t *testing.T, loc string, node any, repoKeys map[string]bool) {
	t.Helper()
	switch v := node.(type) {
	case []any:
		for i, item := range v {
			validateTextMateNode(t, fmt.Sprintf("%s[%d]", loc, i), item, repoKeys)
		}
	case map[string]any:
		if inc, ok := v["include"].(string); ok && strings.HasPrefix(inc, "#") {
			ref := strings.TrimPrefix(inc, "#")
			if !repoKeys[ref] {
				t.Errorf("%s: include %q not found in repository", loc, inc)
			}
		}
		for _, pair := range [][2]string{
			{"match", "captures"},
			{"begin", "beginCaptures"},
			{"end", "endCaptures"},
			{"while", "whileCaptures"},
		} {
			patVal, hasPat := v[pair[0]]
			if !hasPat {
				continue
			}
			pat, ok := patVal.(string)
			if !ok || pat == "" {
				t.Errorf("%s.%s must be a non-empty string", loc, pair[0])
				continue
			}
			if err := validateTextMateRegex(pat); err != nil {
				t.Errorf("%s.%s invalid regex %q: %v", loc, pair[0], pat, err)
				continue
			}
			if capsVal, hasCaps := v[pair[1]]; hasCaps {
				validateTextMateCaptures(t, loc+"."+pair[1], pat, capsVal)
			}
		}
		if patterns, ok := v["patterns"]; ok {
			validateTextMateNode(t, loc+".patterns", patterns, repoKeys)
		}
	}
}

func validateTextMateCaptures(t *testing.T, loc, pattern string, capsVal any) {
	t.Helper()
	caps, ok := capsVal.(map[string]any)
	if !ok {
		t.Errorf("%s: captures must be a JSON object", loc)
		return
	}
	maxGroup := countCapturingGroups(pattern)
	for key, entryVal := range caps {
		idx, err := strconv.Atoi(key)
		if err != nil || idx < 0 {
			t.Errorf("%s: capture key %q must be a non-negative integer", loc, key)
			continue
		}
		if idx > maxGroup {
			t.Errorf("%s: capture group %d exceeds %d capturing group(s) in %q", loc, idx, maxGroup, pattern)
		}
		entry, ok := entryVal.(map[string]any)
		if !ok {
			t.Errorf("%s[%s]: capture entry must be an object", loc, key)
			continue
		}
		if nameVal, hasName := entry["name"]; hasName {
			if s, ok := nameVal.(string); !ok || s == "" {
				t.Errorf("%s[%s].name must be a non-empty string", loc, key)
			}
		}
	}
}

// validateTextMateRegex compiles pattern with Go's RE2 engine after decomposing
// Oniguruma lookarounds ((?=...), (?!...), (?<=...), (?<!...)) and recursively
// validating each lookaround's inner expression.
func validateTextMateRegex(pattern string) error {
	var out strings.Builder
	inClass := false
	classStart := false
	for i := 0; i < len(pattern); i++ {
		ch := pattern[i]
		if ch == '\\' {
			if i+1 >= len(pattern) {
				return fmt.Errorf("dangling trailing backslash")
			}
			out.WriteByte(ch)
			out.WriteByte(pattern[i+1])
			i++
			classStart = false
			continue
		}
		if inClass {
			out.WriteByte(ch)
			if ch == ']' && !classStart {
				inClass = false
			} else if ch == '^' && classStart {
				// Leading negation still allows literal ']' immediately after.
			} else {
				classStart = false
			}
			continue
		}
		if ch == '[' {
			inClass = true
			classStart = true
			out.WriteByte(ch)
			continue
		}
		if ch == '(' && i+2 < len(pattern) && pattern[i+1] == '?' {
			prefixLen := 0
			switch {
			case pattern[i+2] == '=' || pattern[i+2] == '!':
				prefixLen = 3
			case i+3 < len(pattern) && pattern[i+2] == '<' && (pattern[i+3] == '=' || pattern[i+3] == '!'):
				prefixLen = 4
			}
			if prefixLen > 0 {
				end, err := findMatchingParen(pattern, i)
				if err != nil {
					return err
				}
				inner := pattern[i+prefixLen : end]
				if err := validateTextMateRegex(inner); err != nil {
					return fmt.Errorf("inside lookaround %q: %w", pattern[i:end+1], err)
				}
				out.WriteString("(?:)")
				i = end
				continue
			}
		}
		out.WriteByte(ch)
	}
	if inClass {
		return fmt.Errorf("unclosed character class '['")
	}
	_, err := regexp.Compile(out.String())
	return err
}

func findMatchingParen(pattern string, openIdx int) (int, error) {
	depth := 0
	inClass := false
	classStart := false
	for i := openIdx; i < len(pattern); i++ {
		ch := pattern[i]
		if ch == '\\' {
			if i+1 >= len(pattern) {
				return -1, fmt.Errorf("dangling backslash inside group")
			}
			i++
			classStart = false
			continue
		}
		if inClass {
			if ch == ']' && !classStart {
				inClass = false
			} else if ch != '^' || !classStart {
				classStart = false
			}
			continue
		}
		switch ch {
		case '[':
			inClass = true
			classStart = true
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return i, nil
			}
		}
	}
	return -1, fmt.Errorf("unclosed group '(' at offset %d", openIdx)
}

func countCapturingGroups(pattern string) int {
	count := 0
	inClass := false
	classStart := false
	for i := 0; i < len(pattern); i++ {
		ch := pattern[i]
		if ch == '\\' {
			i++
			classStart = false
			continue
		}
		if inClass {
			if ch == ']' && !classStart {
				inClass = false
			} else if ch != '^' || !classStart {
				classStart = false
			}
			continue
		}
		switch ch {
		case '[':
			inClass = true
			classStart = true
		case '(':
			if i+1 < len(pattern) && pattern[i+1] == '?' {
				if i+3 < len(pattern) && pattern[i+2] == '<' && pattern[i+3] != '=' && pattern[i+3] != '!' {
					count++
				}
			} else {
				count++
			}
		}
	}
	return count
}

func containsWholeWord(text, word string) bool {
	re := regexp.MustCompile(`\b` + regexp.QuoteMeta(word) + `\b`)
	return re.MatchString(text)
}

func sortedKeys(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func lspFrame(body string) string {
	return fmt.Sprintf("Content-Length: %d\r\n\r\n%s", len(body), body)
}

func lspInitializeCapabilities(t *testing.T) (commands map[string]bool, tokenTypes map[string]bool) {
	t.Helper()
	input := lspFrame(`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}`) +
		lspFrame(`{"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}`) +
		lspFrame(`{"jsonrpc":"2.0","method":"exit","params":null}`)

	var out bytes.Buffer
	if err := server.Serve(strings.NewReader(input), &out, io.Discard); err != nil {
		t.Fatalf("lsp server.Serve failed: %v", err)
	}

	reader := bufio.NewReader(&out)
	contentLen := -1
	for {
		line, err := reader.ReadString('\n')
		if err != nil {
			t.Fatalf("reading LSP initialize headers: %v", err)
		}
		trimmed := strings.TrimRight(line, "\r\n")
		if trimmed == "" {
			break
		}
		if strings.HasPrefix(strings.ToLower(trimmed), "content-length:") {
			n, err := strconv.Atoi(strings.TrimSpace(trimmed[len("content-length:"):]))
			if err != nil {
				t.Fatalf("invalid Content-Length header %q: %v", trimmed, err)
			}
			contentLen = n
		}
	}
	if contentLen <= 0 {
		t.Fatalf("missing Content-Length header in LSP initialize response")
	}
	payload := make([]byte, contentLen)
	if _, err := io.ReadFull(reader, payload); err != nil {
		t.Fatalf("reading LSP initialize body: %v", err)
	}
	var resp struct {
		Result struct {
			Capabilities struct {
				ExecuteCommandProvider struct {
					Commands []string `json:"commands"`
				} `json:"executeCommandProvider"`
				SemanticTokensProvider struct {
					Legend struct {
						TokenTypes []string `json:"tokenTypes"`
					} `json:"legend"`
				} `json:"semanticTokensProvider"`
			} `json:"capabilities"`
		} `json:"result"`
	}
	if err := json.Unmarshal(payload, &resp); err != nil {
		t.Fatalf("invalid LSP initialize JSON: %v\n%s", err, payload)
	}
	commands = map[string]bool{}
	for _, cmd := range resp.Result.Capabilities.ExecuteCommandProvider.Commands {
		commands[cmd] = true
	}
	tokenTypes = map[string]bool{}
	for _, tok := range resp.Result.Capabilities.SemanticTokensProvider.Legend.TokenTypes {
		tokenTypes[tok] = true
	}
	return commands, tokenTypes
}
