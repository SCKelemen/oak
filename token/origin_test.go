package token

import "testing"

// Origin reads the stamp `package#file`, with or without the instance a
// specialization's tokens carry after it (docs/spec/83-modules.md section
// 7). The C backend and the model checker read the stamp on their own and
// kept the instance: an assertion in a generic function of the standard
// library reported "<stdlib>/rings.oak|rings__mpsc_upublish_u32:599".
func TestOriginLeavesTheInstanceOut(t *testing.T) {
	for _, tt := range []struct{ context, pkg, file string }{
		{"", "", ""},
		{"std", "std", ""},
		{"rings#<stdlib>/rings.oak", "rings", "<stdlib>/rings.oak"},
		{"rings#<stdlib>/rings.oak|rings__mpsc_upublish_u32", "rings", "<stdlib>/rings.oak"},
		{"example.com/traps/fuzz#/work/fuzz/fuzz.oak|example_dcom_straps_sfuzz__check_u32|return:3", "example.com/traps/fuzz", "/work/fuzz/fuzz.oak"},
		// A file name may contain '#': the package path never does.
		{"main#/work/notes#1.oak", "main", "/work/notes#1.oak"},
		// A single-source build stamps a specialization with the instance
		// alone: a package-less context, as before.
		{"id_u32", "id_u32", ""},
	} {
		pkg, file := Token{SemanticContext: tt.context}.Origin()
		if pkg != tt.pkg || file != tt.file {
			t.Errorf("Origin of %q = (%q, %q), want (%q, %q)", tt.context, pkg, file, tt.pkg, tt.file)
		}
	}
}
