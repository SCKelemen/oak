package compiler

import (
	"fmt"
	"reflect"
	"regexp"
	"testing"
	"time"

	"github.com/SCKelemen/oak/borrowchecker"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/regressions"
)

// A diagnostic is the same from one run to the next, in its texts and in
// the payload a tool reads (docs/spec/15-diagnostics.md section 11). A
// checker's own name of something the program has no name for is nothing
// a reader can place, and one that is made from the address of a node is
// another text in every run and in every copy of the tree.

var (
	// checkersName is a name a checker gives what the program does not
	// name: `$argument:1:0x14000a2c0`, `$backing:3:0`.
	checkersName = regexp.MustCompile(`\$[a-z]+:[0-9]`)
	// addressLike is a pointer as Go prints one.
	addressLike = regexp.MustCompile(`0x[0-9a-f]{6,}`)
)

// payloadStrings returns every string a payload holds, by the path to it.
func payloadStrings(path string, v reflect.Value, found map[string]string) {
	switch v.Kind() {
	case reflect.String:
		found[path] = v.String()
	case reflect.Interface, reflect.Pointer:
		if !v.IsNil() {
			payloadStrings(path, v.Elem(), found)
		}
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			payloadStrings(path+"."+v.Type().Field(i).Name, v.Field(i), found)
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			payloadStrings(fmt.Sprintf("%s[%d]", path, i), v.Index(i), found)
		}
	case reflect.Map:
		for _, key := range v.MapKeys() {
			payloadStrings(fmt.Sprintf("%s[%v]", path, key.Interface()), v.MapIndex(key), found)
		}
	}
}

// diagnosticAddresses returns what in a diagnostic is a checker's own name
// or looks like an address: in a text, the first; in the payload, both.
func diagnosticAddresses(d *diagnostic.Diagnostic) []string {
	var found []string
	texts := map[string]string{"the title": d.Title, "the message": d.Message}
	for i, label := range d.Labels {
		texts[fmt.Sprintf("label %d", i)] = label.Message
	}
	for i, advice := range d.Advice {
		texts[fmt.Sprintf("advice %d", i)] = advice.Message
	}
	for i, related := range d.RelatedInformation {
		texts[fmt.Sprintf("related information %d", i)] = related.Message
	}
	for where, text := range texts {
		if name := checkersName.FindString(text); name != "" {
			found = append(found, fmt.Sprintf("%s holds the checker's name %q", where, name))
		}
	}
	if d.Data == nil {
		return found
	}
	held := map[string]string{}
	payloadStrings("the payload", reflect.ValueOf(d.Data), held)
	for where, text := range held {
		if name := checkersName.FindString(text); name != "" {
			found = append(found, fmt.Sprintf("%s holds the checker's name %q", where, name))
		}
		if address := addressLike.FindString(text); address != "" {
			found = append(found, fmt.Sprintf("%s holds what looks like an address, %q", where, address))
		}
	}
	return found
}

// TestNoDiagnosticOfTheCorpusHoldsAnAddress reads every case of the
// corpus as `oak vet` reads it and as a build does, and holds each
// diagnostic of the model or of the refusal to texts and a payload
// without a checker's own name and without an address.
func TestNoDiagnosticOfTheCorpusHoldsAnAddress(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	started := time.Now()
	programs, read, payloads, assumptions, stopped := 0, 0, 0, 0, 0
	for _, c := range cases {
		comp, err := libraryMarkCompilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		programs++
		for _, asBuilt := range []bool{false, true} {
			var diagnostics []*diagnostic.Diagnostic
			func() {
				defer func() {
					// A case that stops the compiler is its own lane's to
					// judge; it has no diagnostics to read here.
					if recover() != nil {
						stopped++
					}
				}()
				model, err := libraryMarkModel(comp, asBuilt)
				if refusal, coded := err.(*DiagnosticError); coded {
					diagnostics = refusal.Diagnostics
				} else if err == nil {
					diagnostics = model.Diagnostics
				}
			}()
			for _, d := range diagnostics {
				if d == nil {
					continue
				}
				read++
				if d.Data != nil {
					payloads++
				}
				if _, isAssumption := d.Data.(borrowchecker.UnsafeAssumptionData); isAssumption {
					assumptions++
				}
				for _, found := range diagnosticAddresses(d) {
					t.Errorf("%s (as a build reads it: %t): %s at %d:%d: %s", c.Name, asBuilt, d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, found)
				}
			}
		}
	}
	if assumptions == 0 {
		t.Errorf("no program of %s records an assumption with a payload: the test shows nothing of the one payload that held an address", libraryMarkCorpus)
	}
	t.Logf("%d programs of the corpus, as `oak vet` reads them and as a build does (%d readings stopped the compiler): %d diagnostics, %d with a payload (%d of them assumptions of a borrow); %s",
		programs, stopped, read, payloads, assumptions, time.Since(started).Round(time.Second))
}

// TestAnAssumptionOnAnArgumentIsRecordedOnce: the payload of an assumption
// about a borrow that is written as an argument names the borrow as the
// message does, so the two checks of a build record one assumption and
// the model lists it once, as `oak vet` does.
func TestAnAssumptionOnAnArgumentIsRecordedOnce(t *testing.T) {
	const source = `one: (x: u32): u32 = x + 1
pair: (a: [*]u32, b: [*]u32): u32 {
  i: u32 = 0
  while i < 1 {
    a[0] = a[0] + b[1]
    i = i + 1
  }
  a[0]
}
main: (): i32 {
  mem: [4]u32 = [4]u32{ 20, 21, 0, 0 }
  r: u32 = 0
  unsafe {
    r = pair(span(&mem), span(&mem))
  }
  i32_bits_u32(one(r))
}
`
	for _, asBuilt := range []bool{false, true} {
		comp := New().WithSource("assumption.oak", source).WithCodegenChecks()
		comp.options.InlineHelpers = asBuilt
		model, err := comp.Check().Get()
		if err != nil {
			t.Fatalf("as a build reads it: %t: %v", asBuilt, err)
		}
		recorded := 0
		for _, d := range model.Diagnostics {
			if d.Code != string(borrowchecker.CodeUnsafeAssumption) {
				continue
			}
			recorded++
			data, isAssumption := d.Data.(borrowchecker.UnsafeAssumptionData)
			if !isAssumption {
				t.Fatalf("the assumption carries %T", d.Data)
			}
			if data.RequestedName != "(argument 2)" {
				t.Errorf("as a build reads it: %t: the payload names the requested borrow %q, and the message says %q", asBuilt, data.RequestedName, d.Message)
			}
			for _, found := range diagnosticAddresses(d) {
				t.Errorf("as a build reads it: %t: %s", asBuilt, found)
			}
		}
		if recorded != 1 {
			t.Errorf("as a build reads it: %t: the model lists the assumption %d times", asBuilt, recorded)
		}
	}
}
