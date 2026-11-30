package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/token"
)

// lsp-editors LE-01, LE-12, LE-14, LE-15: validate VS Code extension manifest,
// security settings (machine-overridable serverPath, untrustedWorkspaces),
// separate language IDs for oak.mod / .oakasm, and TextMate keyword coverage.
func TestVSCodeExtensionManifestAndGrammars(t *testing.T) {
	base := filepath.Join("editors", "vscode")

	rawPkg, err := os.ReadFile(filepath.Join(base, "package.json"))
	if err != nil {
		t.Fatal(err)
	}
	var pkg struct {
		Capabilities struct {
			UntrustedWorkspaces struct {
				Supported                string   `json:"supported"`
				RestrictedConfigurations []string `json:"restrictedConfigurations"`
			} `json:"untrustedWorkspaces"`
		} `json:"capabilities"`
		Contributes struct {
			Languages []struct {
				ID         string   `json:"id"`
				Extensions []string `json:"extensions"`
				Filenames  []string `json:"filenames"`
			} `json:"languages"`
			Grammars []struct {
				Language  string `json:"language"`
				ScopeName string `json:"scopeName"`
				Path      string `json:"path"`
			} `json:"grammars"`
			Configuration struct {
				Properties map[string]struct {
					Scope string `json:"scope"`
				} `json:"properties"`
			} `json:"configuration"`
		} `json:"contributes"`
	}
	if err := json.Unmarshal(rawPkg, &pkg); err != nil {
		t.Fatalf("package.json invalid JSON: %v", err)
	}
	if got := pkg.Contributes.Configuration.Properties["oak.serverPath"].Scope; got != "machine-overridable" {
		t.Fatalf("oak.serverPath scope = %q, want machine-overridable", got)
	}
	if pkg.Capabilities.UntrustedWorkspaces.Supported != "limited" {
		t.Fatalf("untrustedWorkspaces.supported = %q, want limited", pkg.Capabilities.UntrustedWorkspaces.Supported)
	}

	langIDs := map[string]bool{}
	for _, lang := range pkg.Contributes.Languages {
		langIDs[lang.ID] = true
		if lang.ID == "oak" {
			for _, f := range lang.Filenames {
				if f == "oak.mod" {
					t.Fatalf("oak.mod must use its own language id (oak-mod), not oak")
				}
			}
		}
	}
	for _, want := range []string{"oak", "oak-mod", "oak-asm"} {
		if !langIDs[want] {
			t.Fatalf("missing language id %q in package.json", want)
		}
	}

	// Verify all JSON files referenced by grammars and language-configuration parse cleanly.
	for _, g := range pkg.Contributes.Grammars {
		data, err := os.ReadFile(filepath.Join(base, g.Path))
		if err != nil {
			t.Fatalf("grammar %s unreadable: %v", g.Path, err)
		}
		var doc map[string]any
		if err := json.Unmarshal(data, &doc); err != nil {
			t.Fatalf("grammar %s invalid JSON: %v", g.Path, err)
		}
	}
	langCfgRaw, err := os.ReadFile(filepath.Join(base, "language-configuration.json"))
	if err != nil {
		t.Fatal(err)
	}
	var langCfg struct {
		Comments struct {
			LineComment  string   `json:"lineComment"`
			BlockComment []string `json:"blockComment"`
		} `json:"comments"`
	}
	if err := json.Unmarshal(langCfgRaw, &langCfg); err != nil {
		t.Fatalf("language-configuration.json invalid JSON: %v", err)
	}
	if len(langCfg.Comments.BlockComment) != 2 || langCfg.Comments.BlockComment[0] != "/*" || langCfg.Comments.BlockComment[1] != "*/" {
		t.Fatalf("language-configuration.json missing blockComment /* */: %+v", langCfg.Comments)
	}

	// Every reserved keyword from token.Keywords() must appear in oak.tmLanguage.json.
	tmRaw, err := os.ReadFile(filepath.Join(base, "syntaxes", "oak.tmLanguage.json"))
	if err != nil {
		t.Fatal(err)
	}
	tmText := string(tmRaw)
	for _, kw := range token.Keywords() {
		if !strings.Contains(tmText, kw) {
			t.Errorf("reserved keyword %q from token.Keywords() missing from oak.tmLanguage.json", kw)
		}
	}
	for _, extra := range []string{"theorem", "protocol", "forall", "exists", "f8e4m3", "f8e5m2", "u128", "ptr", "string"} {
		if !strings.Contains(tmText, extra) {
			t.Errorf("language word/type %q missing from oak.tmLanguage.json", extra)
		}
	}

	// extension.js must not push client.start() directly into subscriptions.
	extRaw, err := os.ReadFile(filepath.Join(base, "src", "extension.js"))
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(extRaw), "subscriptions.push(client.start())") {
		t.Fatal("extension.js must not push client.start() Promise directly as a Disposable")
	}
}
