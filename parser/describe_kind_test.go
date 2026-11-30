package parser

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/token"
)

// describeKind has a spelling for every kind of token, and none is the
// kind's own name.
func TestEveryTokenKindHasASourceSpelling(t *testing.T) {
	for kind := token.ILLEGAL; kind <= token.RETURN; kind++ {
		name := kind.String()
		if strings.HasPrefix(name, "token(") {
			continue // not a kind: the bounds of the keyword range
		}
		spelled := describeKind(kind)
		if spelled == "" || tokenKindName.MatchString(spelled) {
			t.Errorf("describeKind(%s) = %q", name, spelled)
		}
		if quoted := "'" + name + "'"; spelled != quoted && !strings.Contains(spelled, " ") {
			t.Errorf("describeKind(%s) = %q: neither the kind's text in quotes nor a description", name, spelled)
		}
	}
}
