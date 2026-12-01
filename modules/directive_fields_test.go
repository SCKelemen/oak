package modules

import (
	"slices"
	"strings"
	"testing"
)

// DirectiveFields reads one line of oak.mod as ParseManifest does: the
// fields of the directive without the line's comment, so a tool that
// rewrites a manifest line by line (`oak mod edit`) finds a pinned
// `require` (docs/spec/83-modules.md section 4.4) where the parser does.
// Splitting the raw line on white space took a comment for a URL and a
// digest, and a pinned line with a comment for something else.
func TestDirectiveFieldsReadALineAsTheParserDoes(t *testing.T) {
	digest := "sha256:" + strings.Repeat("ab", 32)
	for _, c := range []struct {
		line string
		want []string
	}{
		{"", nil},
		{"   \t", nil},
		{"// require example.com/dep 1.0.0", nil},
		{"require example.com/dep 1.0.0", []string{"require", "example.com/dep", "1.0.0"}},
		{"require example.com/dep 1.0.0 // why", []string{"require", "example.com/dep", "1.0.0"}},
		{"\trequire\texample.com/dep\t1.0.0\t//\twhy", []string{"require", "example.com/dep", "1.0.0"}},
		{"require example.com/dep 1.0.0 https://example.com/dep.tar.gz " + digest,
			[]string{"require", "example.com/dep", "1.0.0", "https://example.com/dep.tar.gz", digest}},
		{"require example.com/dep 1.0.0 https://example.com/dep.tar.gz " + digest + " // audited twice",
			[]string{"require", "example.com/dep", "1.0.0", "https://example.com/dep.tar.gz", digest}},
		{"replace example.com/dep => ../dep // local", []string{"replace", "example.com/dep", "=>", "../dep"}},
	} {
		if got := DirectiveFields(c.line); !slices.Equal(got, c.want) {
			t.Errorf("DirectiveFields(%q) = %q, want %q", c.line, got, c.want)
		}
		// The parser agrees on every `require` line: the fields are the
		// requirement it records.
		if len(c.want) < 3 || c.want[0] != "require" {
			continue
		}
		manifest, err := ParseManifest("module example.com/app\n" + c.line + "\n")
		if err != nil {
			t.Errorf("%q: %v", c.line, err)
			continue
		}
		requirement := manifest.Requires[0]
		parsed := []string{"require", requirement.Path, requirement.Version.String()}
		if requirement.Location != "" {
			parsed = append(parsed, requirement.Location, requirement.Digest)
		}
		if !slices.Equal(parsed, c.want) {
			t.Errorf("ParseManifest reads %q as %q, DirectiveFields as %q", c.line, parsed, c.want)
		}
	}
}
