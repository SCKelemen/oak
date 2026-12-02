package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"go.yaml.in/yaml/v3"
)

var (
	workflowHexSHA  = regexp.MustCompile(`^[0-9a-f]{40}$`)
	workflowUsesRe  = regexp.MustCompile(`(?m)^\s*(?:-\s*)?uses:\s*([^\s#]+)`)
	dangerousEvents = []string{"pull_request_target", "workflow_run", "issue_comment"}
)

// TestWorkflowsSecurity enforces repository CI supply-chain hygiene (roadmap
// R6 / CIR-10): every GitHub Actions workflow must parse as valid YAML, declare
// explicit top-level read-only permissions, pin every external action to a full
// 40-character commit SHA, avoid dangerous privileged triggers, and avoid
// unpinned `releases/latest/download/` fetches.
func TestWorkflowsSecurity(t *testing.T) {
	files, err := filepath.Glob(filepath.Join(".github", "workflows", "*.yml"))
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Fatal("no workflow files found under .github/workflows")
	}

	for _, file := range files {
		name := filepath.Base(file)
		t.Run(name, func(t *testing.T) {
			raw, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			text := string(raw)

			// 1. Valid YAML document.
			var doc map[string]any
			if err := yaml.Unmarshal(raw, &doc); err != nil {
				t.Fatalf("invalid YAML: %v", err)
			}

			// 2. Explicit top-level permissions (no inherited default write token).
			perms, hasPerms := doc["permissions"]
			if !hasPerms || perms == nil {
				t.Errorf("missing explicit top-level permissions block")
			} else if permMap, ok := perms.(map[string]any); ok {
				for scope, level := range permMap {
					if lvl, _ := level.(string); lvl == "write" {
						t.Errorf("top-level permissions grants write on %q (scope write permissions to the single job that needs them)", scope)
					}
				}
			} else if permStr, ok := perms.(string); ok && permStr != "read-all" {
				t.Errorf("unexpected top-level permissions scalar %q", permStr)
			}

			// 3. No dangerous privileged event triggers.
			if onVal, ok := doc["on"]; ok {
				if onMap, ok := onVal.(map[string]any); ok {
					for _, ev := range dangerousEvents {
						if _, present := onMap[ev]; present {
							t.Errorf("forbidden privileged trigger %q", ev)
						}
					}
				}
			}

			// 4. Every external `uses:` must be pinned to a 40-char commit SHA.
			for _, m := range workflowUsesRe.FindAllStringSubmatch(text, -1) {
				ref := m[1]
				if strings.HasPrefix(ref, "./") || strings.HasPrefix(ref, "docker://") {
					continue
				}
				at := strings.LastIndexByte(ref, '@')
				if at < 0 {
					t.Errorf("external action %q has no @<sha> pin", ref)
					continue
				}
				pin := ref[at+1:]
				if !workflowHexSHA.MatchString(pin) {
					t.Errorf("external action %q is not pinned to a 40-char commit SHA (got %q)", ref, pin)
				}
			}

			// 5. No unpinned `releases/latest/download/` downloads.
			if strings.Contains(text, "releases/latest/download/") {
				t.Errorf("workflow contains unpinned releases/latest/download/ URL")
			}
		})
	}
}
