package diagnostic

import (
	"fmt"
	"go/ast"
	gotoken "go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// The count of fallback sites (docs/spec/15-diagnostics.md section 2.2,
// item 6).
//
// fallbackPrinters lets a few packages print the fallback of a family, and
// says that the list is there to shrink. Nothing held it to that: between
// the v1 review of 2026-11 and the inventory of 2026-12-01 the type checker,
// the parser and the borrow checker went from 427 sites that print a
// fallback to 450, because a new diagnostic in a listed package takes the
// fallback as easily as a code. This test counts the sites of each listed
// package and holds each count to the number recorded here. A count above
// its number is a new diagnostic without a code. A count below it is a site
// that took a code, and the number is lowered to the count, so that the
// place it freed is not taken by a new one.
//
// The count is the one of the review's report (diagnostics, appendix A),
// over Go that is not a test. A site is a call of a function through which
// a package prints its fallback (fallbackHelpers), a use of the fallback's
// constant, or a call of a constructor of this package that takes no code.
// The constructor inside a helper is how the helper prints, and is the one
// thing not counted. The test parses the source and builds nothing.

// fallbackHelpers names the functions through which a package prints the
// fallback of its family.
var fallbackHelpers = map[string][]string{
	"parser":        {"addErrorAtToken", "addErrorAtCurrentToken", "addErrorAtPeekToken"},
	"typechecker":   {"addError"},
	"borrowchecker": {"addError"},
}

// fallbackSites is the number of sites at which each package of
// fallbackPrinters prints the fallback. A number only falls: a change that
// gives a diagnostic a code lowers it, and a package whose number reaches
// zero leaves fallbackPrinters.
var fallbackSites = map[string]map[string]int{
	"OAK-P0000": {"parser": 95},
	"OAK-T0000": {"typechecker": 279},
	"OAK-B0000": {"borrowchecker": 25},
	"OAK-C0000": {"compiler": 34, "playground": 1, "server": 1},
}

// TestFallbackSitesOnlyFall holds the tree to the recorded counts.
func TestFallbackSitesOnlyFall(t *testing.T) {
	problems, err := fallbackSiteProblems("..", fallbackPrinters, fallbackHelpers, fallbackSites)
	if err != nil {
		t.Fatal(err)
	}
	for _, problem := range problems {
		t.Error(problem)
	}
}

// TestFallbackSitesRefuse holds the count to what it says it refuses. Each
// case is a small tree: the tree as it is holds, and each change is the one
// problem named.
func TestFallbackSitesRefuse(t *testing.T) {
	const (
		header = "package typechecker\n\nimport (\n\t\"example.com/tree/diagnostic\"\n\t\"example.com/tree/lsp\"\n)\n\n"
		helper = "type checker struct{}\n\nfunc (c *checker) addError(message string) {\n\t_ = diagnostic.NewDiagnostic(lsp.Range{}, \"typechecker\", message)\n}\n\n"
	)
	base := func() map[string]string {
		return map[string]string{
			"go.mod":               "module example.com/tree\n",
			"diagnostic/codes.go":  "package diagnostic\n\ntype Code string\n\nconst CodeTypeGeneric Code = \"OAK-T0000\"\n",
			"typechecker/check.go": header + helper + "func (c *checker) check() {\n\tc.addError(\"one\")\n\tc.addError(\"two\")\n}\n",
			// A test may print what it likes.
			"typechecker/check_test.go": "package typechecker\n\nfunc (c *checker) more() {\n\tc.addError(\"three\")\n}\n",
		}
	}
	printers := map[string]map[string]string{"OAK-T0000": {"typechecker": "errors that have no code yet"}}
	helpers := map[string][]string{"typechecker": {"addError"}}
	cases := []struct {
		name     string
		change   func(files map[string]string)
		recorded map[string]map[string]int
		want     string // a part of the one problem; "" for a tree that holds
	}{
		{name: "the tree as it is", change: func(map[string]string) {}},
		{
			name: "a new site through the helper",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = "package typechecker\n\nfunc (c *checker) other() {\n\tc.addError(\"three\")\n}\n"
			},
			want: "package typechecker prints the fallback OAK-T0000 at 3 sites, and 2 are recorded: a new diagnostic takes a code",
		},
		{
			name: "a new site that goes around the helper",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = header + "func other() *diagnostic.Diagnostic {\n\treturn diagnostic.NewDiagnostic(lsp.Range{}, \"typechecker\", \"three\")\n}\n"
			},
			want: "typechecker/more.go:9 (diagnostic.NewDiagnostic with the source \"typechecker\")",
		},
		{
			name: "a new site that passes the fallback",
			change: func(files map[string]string) {
				files["typechecker/more.go"] = header + "func other() *diagnostic.Diagnostic {\n\treturn diagnostic.NewDiagnosticWithCode(lsp.Range{}, \"typechecker\", string(diagnostic.CodeTypeGeneric), \"three\")\n}\n"
			},
			want: "typechecker/more.go:9 (CodeTypeGeneric)",
		},
		{
			name: "a site that took a code, and the number as it was",
			change: func(files map[string]string) {
				files["typechecker/check.go"] = header + helper + "func (c *checker) check() {\n\tc.addError(\"one\")\n}\n"
			},
			want: "package typechecker prints the fallback OAK-T0000 at 1 site, and 2 are recorded: lower the number to 1",
		},
		{
			name:     "a printer without a number",
			change:   func(map[string]string) {},
			recorded: map[string]map[string]int{},
			want:     "fallbackSites records no number for package typechecker and OAK-T0000, which prints it at 2 sites",
		},
		{
			name:     "a number for a package that is not a printer",
			change:   func(map[string]string) {},
			recorded: map[string]map[string]int{"OAK-T0000": {"typechecker": 2, "parser": 4}},
			want:     "fallbackSites records 4 sites for package parser and OAK-T0000, and fallbackPrinters does not list the package",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			files := base()
			tc.change(files)
			root := t.TempDir()
			for name, text := range files {
				path := filepath.Join(root, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			recorded := tc.recorded
			if recorded == nil {
				recorded = map[string]map[string]int{"OAK-T0000": {"typechecker": 2}}
			}
			problems, err := fallbackSiteProblems(root, printers, helpers, recorded)
			if err != nil {
				t.Fatal(err)
			}
			switch {
			case tc.want == "" && len(problems) != 0:
				t.Errorf("want no problem, got:\n%s", strings.Join(problems, "\n"))
			case tc.want != "" && (len(problems) != 1 || !strings.Contains(problems[0], tc.want)):
				t.Errorf("want the one problem %q, got %d:\n%s", tc.want, len(problems), strings.Join(problems, "\n"))
			}
		})
	}
}

// fallbackSiteProblems counts the fallback sites of the tree at root and
// returns what does not hold between the counts, the packages that may
// print each fallback, and the recorded numbers.
func fallbackSiteProblems(root string, printers map[string]map[string]string, helpers map[string][]string, recorded map[string]map[string]int) ([]string, error) {
	sites, err := fallbackSitesOf(root, printers, helpers)
	if err != nil {
		return nil, err
	}
	var out problems
	plural := func(n int) string {
		if n == 1 {
			return "1 site"
		}
		return strconv.Itoa(n) + " sites"
	}
	codes := make([]string, 0, len(printers))
	for code := range printers {
		codes = append(codes, code)
	}
	sort.Strings(codes)
	for _, code := range codes {
		packages := make([]string, 0, len(printers[code]))
		for pkg := range printers[code] {
			packages = append(packages, pkg)
		}
		sort.Strings(packages)
		for _, pkg := range packages {
			found := sites[code][pkg]
			number, isRecorded := recorded[code][pkg]
			switch {
			case !isRecorded:
				out.add("fallbackSites records no number for package %s and %s, which prints it at %s: record the count, so that it only falls", pkg, code, plural(len(found)))
			case len(found) > number:
				out.add("package %s prints the fallback %s at %s, and %d are recorded: a new diagnostic takes a code (docs/spec/15-diagnostics.md section 2.2), it does not raise the number. The sites: %s", pkg, code, plural(len(found)), number, strings.Join(found, ", "))
			case len(found) < number:
				out.add("package %s prints the fallback %s at %s, and %d are recorded: lower the number to %d in fallbackSites, so that the count cannot rise again", pkg, code, plural(len(found)), number, len(found))
			}
		}
	}
	for code, numbers := range recorded {
		for pkg, number := range numbers {
			if _, listed := printers[code][pkg]; !listed {
				out.add("fallbackSites records %d sites for package %s and %s, and fallbackPrinters does not list the package: remove the number", number, pkg, code)
			}
		}
	}
	sort.Strings(out)
	return out, nil
}

// fallbackSitesOf returns the sites at which each package of the module at
// root prints a fallback, by fallback and package: `file:line (what)`.
func fallbackSitesOf(root string, printers map[string]map[string]string, helpers map[string][]string) (map[string]map[string][]string, error) {
	module, err := modulePath(root)
	if err != nil {
		return nil, err
	}
	uncoded, _, err := constructors()
	if err != nil {
		return nil, err
	}
	fset, files, paths, err := parseModule(root)
	if err != nil {
		return nil, err
	}
	// The fallback constants are those of package diagnostic, by name: a
	// package that needs one refers to it or declares a name for it.
	constants := map[string]string{}
	for _, file := range files {
		if file.Name.Name != "diagnostic" {
			continue
		}
		ast.Inspect(file, func(node ast.Node) bool {
			spec, isSpec := node.(*ast.ValueSpec)
			if !isSpec {
				return true
			}
			for k, name := range spec.Names {
				if k >= len(spec.Values) {
					continue
				}
				if literal, code := codeLiteral(spec.Values[k]); literal != nil && strings.HasSuffix(code, "0000") {
					constants[name.Name] = code
				}
			}
			return true
		})
	}
	sites := map[string]map[string][]string{}
	add := func(code, pkg string, i int, node ast.Node, what string) {
		if sites[code] == nil {
			sites[code] = map[string][]string{}
		}
		sites[code][pkg] = append(sites[code][pkg], fmt.Sprintf("%s:%d (%s)", paths[i], fset.Position(node.Pos()).Line, what))
	}
	for i, file := range files {
		pkg := file.Name.Name
		if pkg == "diagnostic" {
			continue
		}
		imported := ""
		for _, spec := range file.Imports {
			if path, _ := strconv.Unquote(spec.Path.Value); path == module+"/diagnostic" {
				imported = "diagnostic"
				if spec.Name != nil {
					imported = spec.Name.Name
				}
			}
		}
		helper := map[string]bool{}
		for _, name := range helpers[pkg] {
			helper[name] = true
		}
		// The fallback a helper of this package prints is the one the
		// package is listed for.
		family := ""
		for code, packages := range printers {
			if _, listed := packages[pkg]; listed && len(helper) != 0 && (family == "" || code < family) {
				family = code
			}
		}
		for _, decl := range file.Decls {
			fn, isFunc := decl.(*ast.FuncDecl)
			inHelper := isFunc && helper[fn.Name.Name]
			ast.Inspect(decl, func(node ast.Node) bool {
				switch n := node.(type) {
				case *ast.ValueSpec:
					// A name a package declares for a fallback constant is
					// not a use of it.
					for _, name := range n.Names {
						if _, isFallback := constants[name.Name]; isFallback {
							return false
						}
					}
				case *ast.Ident:
					if code, isFallback := constants[n.Name]; isFallback {
						add(code, pkg, i, n, n.Name)
					}
				case *ast.CallExpr:
					selector, isSelector := n.Fun.(*ast.SelectorExpr)
					if !isSelector {
						return true
					}
					qualifier, isName := selector.X.(*ast.Ident)
					if isName && imported != "" && qualifier.Name == imported {
						// A constructor that takes no code prints the
						// fallback of its source's family.
						sourceAt, isUncoded := uncoded[selector.Sel.Name]
						if !isUncoded || sourceAt >= len(n.Args) || inHelper {
							return true
						}
						literal, isLiteral := n.Args[sourceAt].(*ast.BasicLit)
						if !isLiteral || literal.Kind != gotoken.STRING {
							return true
						}
						name, _ := strconv.Unquote(literal.Value)
						if category := categoryForSource(name); category != CategoryUnknown {
							add(string(defaultCode(category)), pkg, i, n, fmt.Sprintf("diagnostic.%s with the source %q", selector.Sel.Name, name))
						}
						return true
					}
					if helper[selector.Sel.Name] && family != "" {
						add(family, pkg, i, n, selector.Sel.Name)
					}
				}
				return true
			})
		}
	}
	return sites, nil
}
