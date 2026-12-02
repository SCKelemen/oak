package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// The library mark (ast.CallLibrary, docs/notes/library-language-requests-2026-11.md
// D46). A call written `arm64.rev32(x)`, `simd.add_u32x4(a, b)` or
// `c.Int(n)` is a call of a compiler-known library when the name before the
// dot names the library, and a method or a uniform call when it names a
// binding of the program (docs/spec/92-ffi.md section 2). The checker
// writes down which, for the stages after it to ask in place of the
// spelling. These tests hold the two things that makes safe:
//
//   - a call of the library carries the mark where a stage reads it: in
//     the program the checker typed and in every body the native lane
//     lowers, which is the body its verifier judges the lowering against;
//   - a call through a binding of the program does not.
//
// They read the trees a compilation makes, from outside it: nothing here
// is on the path of a build.

// envLibraryMark asks for the part that lowers the standard library and
// the regression corpus through the native lane, which takes minutes, and
// envLibraryMarkPrograms names a directory to write the generated programs
// to (library_mark_programs_test.go).
const (
	envLibraryMark         = "OAK_LIBRARY_MARK"
	envLibraryMarkPrograms = "OAK_LIBRARY_MARK_PROGRAMS"
)

// libraryMarkCorpus is the regression corpus, from this directory, and
// libraryMarkOwnCases the names of the cases written for the mark: the only
// programs of the corpus that may hold a call through a binding that a
// stage took for the library's by its spelling (libraryCallAudit.moved).
const (
	libraryMarkCorpus   = "../regressions/cases"
	libraryMarkOwnCases = "post-review/d46-"
)

// writtenAsLibraryCall destructures a call whose callee is written as a
// member of something named like a compiler-known library, with a bracket
// after the member or without: `arm64.rev32(x)`, `c.borrow[u8](p, n)`. It
// reads the spelling alone: what the test compares the mark with.
func writtenAsLibraryCall(call *ast.InvocationExpression) (library, member string, written bool) {
	callee := call.Function
	if index, isIndex := callee.(*ast.IndexExpression); isIndex && !index.Dot {
		callee = index.Left
	}
	access, isAccess := callee.(*ast.IndexExpression)
	if !isAccess || !access.Dot {
		return "", "", false
	}
	base, isName := access.Left.(*ast.Identifier)
	label, isLabel := access.Index.(*ast.Identifier)
	if !isName || !isLabel || !typechecker.CompilerKnownLibrary(base.Value) {
		return "", "", false
	}
	return base.Value, label.Value, true
}

// libraryCallAudit is what a walk found of the calls written as a member
// of a compiler-known library.
type libraryCallAudit struct {
	// library counts the calls of the library, which carry the mark, and
	// own the calls through a binding of the program, which carry none.
	library, own int
	// moved are the calls through a binding that a stage outside the
	// native lane took for the library's while it read the spelling, so
	// the calls whose reading moved when the stage asked the mark instead:
	// a call the checker resolved to no method, which is a call through an
	// element of a field (`c.borrow[0](x)` under a local `c`: the effect
	// analysis, the C emitter and the borrow checker knew the bracketed
	// forms of `c` by their shape), and a method `disown` of a binding
	// named `c` (the borrow checker knew `c.disown(b)` by its shape).
	moved []string
	// unmarked are the calls of the library that carry no mark, and
	// shadowed the calls that carry the mark and are no call of the
	// library: the receiver is a binding of the program, or the callee is
	// not written as a member of a library at all. Each names the
	// function, the call and where the call comes from. strangers are the
	// marked calls of a member the catalog of `arm64` or of `simd` lacks.
	unmarked, shadowed, strangers []string
	// written are the calls of the library by place and callee, for the
	// comparison of a rewritten body with the body it was rewritten from.
	written map[string]bool
	// untyped counts the calls written as a member of a library in a
	// generic function declared in a body. Such a declaration stays in the
	// body beside the instances the checker makes of it
	// (typechecker/local_instances.go): the checker types the instances
	// and never the declaration, and no lane lowers it, so its calls carry
	// no mark, and they are counted and not judged.
	untyped int
}

func (a *libraryCallAudit) add(b *libraryCallAudit) {
	a.library += b.library
	a.own += b.own
	a.untyped += b.untyped
	a.moved = append(a.moved, b.moved...)
	a.unmarked = append(a.unmarked, b.unmarked...)
	a.shadowed = append(a.shadowed, b.shadowed...)
	a.strangers = append(a.strangers, b.strangers...)
}

// libraryNamesOfPackage are the compiler-known library names a program
// declares at its top level: a function, a binding or a type of that
// spelling takes the name everywhere in the package
// (docs/spec/92-ffi.md section 2).
func libraryNamesOfPackage(program *ast.Program) map[string]bool {
	names := map[string]bool{}
	for _, stmt := range program.Statements {
		var name *ast.Identifier
		switch decl := stmt.(type) {
		case *ast.FunctionStatement:
			if decl.Receiver == nil {
				name = decl.Name
			}
		case *ast.VariableDeclaration:
			name = decl.Name
		case *ast.ADTType:
			name = decl.Name
		}
		if name != nil && typechecker.CompilerKnownLibrary(name.Value) {
			names[name.Value] = true
		}
	}
	return names
}

// callPlace is where a call stands and what it calls, as a rewritten body
// keeps both of a call it copied.
func callPlace(call *ast.InvocationExpression) string {
	pkg, file := call.Token.Origin()
	return fmt.Sprintf("%s#%s:%d:%d %s", pkg, file, call.Token.Line, call.Token.Column, call.Function.String())
}

// auditLibraryCallsOf walks one function, or a body that stands for the
// function's, and judges every call written as a member of a library: the
// call is the library's when no binding in scope where it stands has the
// library's name (compiler/name_scopes.go resolves the body's binders as
// the checker's scope chain does, and held names the package's).
// from says where a call of this walk comes from, for a failure's message.
func auditLibraryCallsOf(fn *ast.FunctionStatement, body ast.Expression, held map[string]bool, from func(*ast.InvocationExpression) string) *libraryCallAudit {
	owner := "a function without a name"
	if fn != nil && fn.Name != nil {
		owner = ast.SourceSpelling(fn.BindingName())
	}
	audit, walk := libraryCallWalk(owner, held, from)
	switch {
	case fn != nil && body != nil:
		// A body that stands for the function's: its parameters are the
		// function's.
		stand := *fn
		stand.Body = body
		walk.function(&stand, nil)
	case fn != nil:
		walk.function(fn, nil)
	}
	return audit
}

// libraryCallWalk is the walk of auditLibraryCallsOf and what it finds.
func libraryCallWalk(owner string, held map[string]bool, from func(*ast.InvocationExpression) string) (*libraryCallAudit, *nameWalk) {
	audit := &libraryCallAudit{written: map[string]bool{}}
	seen := map[*ast.InvocationExpression]bool{}
	describe := func(call *ast.InvocationExpression) string {
		return fmt.Sprintf("%s: %s at %d:%d, %s", owner, call.String(), call.Token.Line, call.Token.Column, from(call))
	}
	walk := &nameWalk{
		use: func(*ast.Identifier, *nameScope, bool) {},
		within: func(fn *ast.FunctionStatement, body func()) {
			if len(fn.TypeParams) == 0 {
				body()
				return
			}
			walkSyntax(reflect.ValueOf(fn), func(node any) bool {
				call, isCall := node.(*ast.InvocationExpression)
				if !isCall || seen[call] {
					return true
				}
				seen[call] = true
				if _, _, written := writtenAsLibraryCall(call); written {
					audit.untyped++
				}
				if call.CheckedBinding == ast.CallLibrary {
					audit.shadowed = append(audit.shadowed, describe(call)+": it carries the mark in the declaration of a generic function, which no checker types")
				}
				return true
			})
		},
		at: func(expr ast.Expression, scope *nameScope) {
			call, isCall := expr.(*ast.InvocationExpression)
			if !isCall || seen[call] {
				return
			}
			seen[call] = true
			marked := call.CheckedBinding == ast.CallLibrary
			library, member, written := writtenAsLibraryCall(call)
			if !written {
				if marked {
					audit.shadowed = append(audit.shadowed, describe(call)+": it carries the mark and its callee is not written as a member of a library")
				}
				return
			}
			// A message send is the library's form under any binding named
			// `c`: its bracket holds a signature, which no value is indexed
			// by (docs/spec/92-ffi.md section 2.12).
			_, send := typechecker.MessageSendCall(call)
			bound := !send && (held[library] || scope.find(library) != nil)
			switch {
			case marked && bound:
				audit.shadowed = append(audit.shadowed, describe(call)+": it carries the mark, and a binding in scope is named "+library)
			case marked:
				// The second half of what the mark promises: the member is
				// one the library has.
				if library != "c" && !typechecker.KnownLibraryMember(library, member) {
					audit.strangers = append(audit.strangers, describe(call)+": it carries the mark, and the library "+library+" has no member "+member)
				}
				audit.library++
				audit.written[callPlace(call)] = true
			case bound:
				audit.own++
				if call.ResolvedMethod == "" || (library == "c" && member == "disown") {
					audit.moved = append(audit.moved, describe(call))
				}
			default:
				audit.unmarked = append(audit.unmarked, describe(call))
				audit.written[callPlace(call)] = true
			}
		},
	}
	return audit, walk
}

// auditLibraryCalls judges every call of a checked program, function by
// function, and the calls in the initializers of its bindings. instance
// reports the functions the checker made of a generic one.
func auditLibraryCalls(program *ast.Program, instance func(*ast.FunctionStatement) bool) *libraryCallAudit {
	total := &libraryCallAudit{}
	held := libraryNamesOfPackage(program)
	for _, stmt := range program.Statements {
		if decl, isFunction := stmt.(*ast.FunctionStatement); isFunction {
			total.add(auditLibraryCallsOf(decl, nil, held, func(call *ast.InvocationExpression) string {
				return producerOf(decl, call, instance)
			}))
			continue
		}
		// Any other declaration of the package stands in no body: the
		// initializer of a binding. The declaration of a type is not read
		// (nameWalk.statement leaves it alone), so a call in the predicate
		// of a refinement is not judged here.
		audit, walk := libraryCallWalk("a declaration of the package", held, func(*ast.InvocationExpression) string {
			return "in a declaration of the package, as the checker typed it"
		})
		walk.statement(stmt, nil)
		total.add(audit)
	}
	return total
}

// producerOf says where a call of a checked function comes from: the
// function as it is written, the checker's copy of a generic function, or
// syntax a rewrite moved into the function, which stands outside the
// function's own lines or in another file.
func producerOf(fn *ast.FunctionStatement, call *ast.InvocationExpression, instance func(*ast.FunctionStatement) bool) string {
	if instance != nil && instance(fn) {
		return "in an instance of a generic function, the checker's copy of its template, which the checker typed"
	}
	fnPackage, fnFile := fn.Token.Origin()
	callPackage, callFile := call.Token.Origin()
	first, last := fn.Token.Line, fn.EndToken.Line
	if callPackage != fnPackage || callFile != fnFile || (last >= first && (call.Token.Line < first || call.Token.Line > last)) {
		return "moved into the function by a rewrite that ran before the checker (the source inliner, the capturing-literal pass or a derivation), and typed there"
	}
	return "as the function is written, and as the checker typed it"
}

// requireNoLibraryMarkFailure fails for every call of the library without
// the mark and for every marked call that is none.
func requireNoLibraryMarkFailure(t *testing.T, what string, audit *libraryCallAudit) {
	t.Helper()
	for _, call := range audit.unmarked {
		t.Errorf("%s: a call of a compiler-known library carries no mark (ast.CallLibrary): a stage that asks the mark does not know it for the library's: %s", what, call)
	}
	for _, call := range audit.shadowed {
		t.Errorf("%s: a call that is not the library's carries its mark (ast.CallLibrary): a stage that asks the mark lowers a call of the program's as the library's member: %s", what, call)
	}
	for _, call := range audit.strangers {
		t.Errorf("%s: a call carries the mark of a library call (ast.CallLibrary) for a member the library does not have: %s", what, call)
	}
}

// libraryMarkModel checks a program for the mark's tests, held to what the
// code generator lowers as `oak vet` and every build hold it: as `oak vet`
// reads it, or with the source inliner and the rewrites after
// specialization that a build runs before its lanes read the tree
// (Options.InlineHelpers).
func libraryMarkModel(comp Compilation, asBuilt bool) (*SemanticModel, error) {
	comp.codegenChecks = true
	comp.options.InlineHelpers = asBuilt
	return comp.Check().Get()
}

// libraryMarkCompilation is the compilation of one file or one package
// directory, as the command makes it (internal/pkgargs, which this package
// cannot import): a file that imports a package is the one file of a
// package.
func libraryMarkCompilation(path string) (Compilation, error) {
	info, err := os.Stat(path)
	if err != nil {
		return Compilation{}, err
	}
	if info.IsDir() {
		return New().WithPackageDir(path), nil
	}
	source, err := os.ReadFile(path)
	if err != nil {
		return Compilation{}, err
	}
	single := New().WithSource(path, string(source))
	if tree, err := single.Parse().Get(); err == nil {
		for _, stmt := range tree.Root.Statements {
			if imp, isImport := stmt.(*ast.ImportStatement); isImport && (imp.Alias != nil || imp.Path == nil || (imp.Path.Value != "std" && imp.Path.Value != "testing")) {
				return New().WithSessionSources(filepath.Dir(path), map[string]string{path: string(source)}), nil
			}
		}
	}
	return single, nil
}

// TestLibraryMarkPrograms holds the checker to the generated programs
// (library_mark_programs_test.go): in each, the call through the binding
// that has the library's name carries no mark, and the calls of the
// library in the same program carry one, as `oak vet` reads the program
// and as a build does. A program whose binding may not take the name is
// refused.
func TestLibraryMarkPrograms(t *testing.T) {
	programs := libraryPrograms()
	if dir := os.Getenv(envLibraryMarkPrograms); dir != "" {
		writeLibraryPrograms(t, dir, programs)
		t.Logf("wrote %d programs to %s", len(programs), dir)
	}
	kinds := map[string]int{}
	library, own := 0, 0
	for _, p := range programs {
		kinds[p.kind]++
		t.Run(p.name, func(t *testing.T) {
			var comp Compilation
			if text, single := p.files[""]; single {
				comp = New().WithSource(p.name, text)
			} else {
				dir := t.TempDir()
				writeLibraryPrograms(t, dir, []libraryProgram{p})
				comp = New().WithPackageDir(filepath.Join(dir, p.name))
			}
			for _, asBuilt := range []bool{false, true} {
				what := "as `oak vet` reads it"
				if asBuilt {
					what = "as a build reads it"
				}
				model, err := libraryMarkModel(comp, asBuilt)
				if !p.accepted || len(p.files) > 1 {
					if err == nil {
						t.Errorf("%s: the program is accepted, and `%s` there is %s, which may not take the name of a compiler-known library", what, p.member.library, libraryKindDescriptions[p.kind])
					}
					continue
				}
				if err != nil {
					t.Fatalf("%s: %v\n%s", what, err, p.files[""])
				}
				audit := auditLibraryCalls(model.Tree.Root, model.TypeChecker.InstantiatedFunction)
				requireNoLibraryMarkFailure(t, what, audit)
				// A build expands calls, so it holds each call of the
				// program as often as it copied it: the counts are those
				// of the program as written.
				if !asBuilt {
					if audit.library != p.library || audit.own != p.own {
						t.Errorf("%s: %d calls of the library and %d calls through the binding that stay written as a member, want %d and %d\n%s", what, audit.library, audit.own, p.library, p.own, p.files[""])
					}
					library += audit.library
					own += audit.own
				}
			}
		})
	}
	names := make([]string, 0, len(kinds))
	for kind, count := range kinds {
		names = append(names, fmt.Sprintf("%s %d", kind, count))
	}
	sort.Strings(names)
	t.Logf("%d programs (%s): %d calls of the library carry the mark, %d calls through a binding of the library's name carry none", len(programs), strings.Join(names, ", "), library, own)
}

// TestLibraryMarkCorpus checks every program of the regression corpus that
// the front end is to accept, as `oak vet` reads it and as a build does,
// and counts the calls of a compiler-known library that carry no mark and
// the marked calls that are none. Both counts are zero: a call the first
// counts is one a stage that asks the mark takes for a call through a
// value, and a call the second counts one it lowers as the library's.
func TestLibraryMarkCorpus(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	started := time.Now()
	programs, refused, library, own, moved, untyped := 0, 0, 0, 0, 0, 0
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		comp, err := libraryMarkCompilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		programs++
		for _, asBuilt := range []bool{false, true} {
			model, err := libraryMarkModel(comp, asBuilt)
			if err != nil {
				// A case the front end accepts under `oak vet`'s checks
				// and a later gate of this configuration does not is not
				// this test's to judge.
				if !asBuilt {
					refused++
				}
				continue
			}
			audit := auditLibraryCalls(model.Tree.Root, model.TypeChecker.InstantiatedFunction)
			requireNoLibraryMarkFailure(t, c.Name, audit)
			if !asBuilt {
				library += audit.library
				own += audit.own
				untyped += audit.untyped
				// The effect analysis, the C emitter and the borrow checker
				// read such a call as the library's until they asked the
				// mark: a program that holds one means something else to
				// them now. Only the cases written for that may.
				for _, call := range audit.moved {
					moved++
					if !strings.HasPrefix(c.Name, libraryMarkOwnCases) {
						t.Errorf("%s: a call through a binding is one a stage that read the spelling took for the library's: the stages that ask the mark read this program differently than they did: %s", c.Name, call)
					}
				}
			}
		}
	}
	if library == 0 {
		t.Errorf("no program of %s calls a compiler-known library: the counts show nothing", libraryMarkCorpus)
	}
	t.Logf("%d programs of the corpus (%d of them not checked: a gate after the front end's refuses them), as `oak vet` reads them and as a build does: %d calls of a compiler-known library, each with the mark; %d calls through a binding of a library's name, none with it, %d of them calls a stage that read the spelling took for the library's, all in the cases under %s; %d calls in the declaration of a generic function left in a body, which no checker types, not judged; %s",
		programs, refused, library, own, moved, libraryMarkOwnCases, untyped, time.Since(started).Round(time.Second))
}

// libraryMarkLibrarySource is the program that imports the whole library,
// as the instruction census writes it (asm/census): the bootstrap module,
// the testing module, and every package under a name of its own.
func libraryMarkLibrarySource() (source string, packages int) {
	paths := make([]string, 0, len(stdlib.Packages))
	for path := range stdlib.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	var text strings.Builder
	text.WriteString("import(std)\nimport(testing)\n")
	for i, path := range paths {
		fmt.Fprintf(&text, "p%d := import(%q)\n", i, path)
	}
	return text.String(), len(paths)
}

// laneAudit is what the native lane was seen to read: the bodies it
// lowers, which are the bodies its verifier judges a lowering against.
type laneAudit struct {
	mu sync.Mutex
	// from labels the program being lowered.
	from string
	// held are the library names the program declares at its top level.
	held map[string]bool
	// seen are the functions already judged, by the address of the function
	// and of its body, and texts by the function's name and its body's
	// text: the lane lowers one function many times, each time from a copy
	// of its own.
	seen  map[[2]uintptr]bool
	texts map[string]bool
	// bodies counts the distinct bodies judged, typed those of them that
	// are the declaration's own body as the checker typed it, and rewritten
	// those the lane hands its verifier as the reference in place of the
	// declaration's (asm.Function.Body).
	bodies, typed, rewritten int
	// library counts the calls of a library in those bodies, each with the
	// mark, own the calls through a binding of a library's name, and
	// afterChecker the calls of a library in the bodies the checker did not
	// type that are no copy of a call of the declaration: the calls a pass
	// wrote after the checker, which are the realization search's
	// instruction expressions and the `simd.load_…`, `simd.store_…` and the
	// operations between them that the lane's vector rewrites write.
	library, own, afterChecker int
	// unmarked and shadowed are the failures.
	unmarked, shadowed []string
}

// The places a failure names for a call in a body the native lane lowers.
const (
	laneTyped   = "in a body the native lane lowers, as the checker typed it"
	laneCopied  = "in a body the native lane lowers that the checker did not type, a copy of a call of the function's own body: the copy lost the mark"
	laneWritten = "in a body the native lane lowers that the checker did not type, written after the checker by a rewrite of the lane (nativegen) or by the realization search (compiler/native_realize.go): the pass that writes a call of a library marks it where it writes it"
)

// observe judges one body the seam checker was asked about
// (asm.ObserveChecked): the Oak function the assembly was lowered from. It
// is the declaration as the checker typed it, or a body the checker did
// not type: a rewritten body, which is a copy of the declaration's with
// what a rewrite of the lane wrote into it and which the lane hands the
// verifier as its reference (asm.Function.Body), a realization the search
// proposes, or the declaration kept beside a realization. It reads the
// function and keeps nothing of it but addresses and text.
func (l *laneAudit) observe(fn *asm.Function, _ bool) {
	source := fn.Signature
	if source == nil || source.Name == nil || source.Body == nil {
		return
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	address := func(v any) uintptr {
		if value := reflect.ValueOf(v); value.IsValid() && value.Kind() == reflect.Pointer {
			return value.Pointer()
		}
		return 0
	}
	key := [2]uintptr{address(source), address(source.Body)}
	if l.seen[key] {
		return
	}
	l.seen[key] = true
	text := source.Name.Value + "\x00" + source.Body.String()
	if l.texts[text] {
		return
	}
	l.texts[text] = true
	// The function in force under the body's name is the declaration, or
	// the realization that stands for it. The body is the checker's when it
	// is that function's own.
	declared := fn.Callees[source.Name.Value]
	typed := declared == nil || declared.Body == source.Body
	var own map[string]bool
	audit := auditLibraryCallsOf(source, nil, l.held, func(call *ast.InvocationExpression) string {
		if typed {
			return laneTyped
		}
		if own == nil {
			own = auditLibraryCallsOf(declared, nil, l.held, func(*ast.InvocationExpression) string { return "" }).written
		}
		if own[callPlace(call)] {
			return laneCopied
		}
		return laneWritten
	})
	l.bodies++
	if typed {
		l.typed++
	}
	if fn.Body != nil {
		l.rewritten++
	}
	l.library += audit.library + len(audit.shadowed)
	l.own += audit.own
	for _, call := range audit.unmarked {
		l.unmarked = append(l.unmarked, l.from+": "+call)
	}
	for _, call := range audit.strangers {
		l.shadowed = append(l.shadowed, l.from+": "+call)
	}
	if typed {
		// Whether a marked call stands under a binding of the library's
		// name is asked where the checker typed the body, since its scope
		// is what says what the call is. A copy may put a marked call
		// under a binding of the function it lands in, and a realization
		// is written for the library whatever its function's parameters
		// are called: the mark is what says the call is the library's
		// there.
		for _, call := range audit.shadowed {
			l.shadowed = append(l.shadowed, l.from+": "+call)
		}
		return
	}
	if own == nil {
		own = auditLibraryCallsOf(declared, nil, l.held, func(*ast.InvocationExpression) string { return "" }).written
	}
	for place := range audit.written {
		if !own[place] {
			l.afterChecker++
		}
	}
}

// libraryMarkLaneSwitches are the variables of the environment that change
// what the native lane lowers (compiler/native_bodies.go, native_search.go,
// native_realize.go): none is set while the lane is read, as for the
// instruction census.
var libraryMarkLaneSwitches = []string{
	"OAK_NATIVE_ONLY", "OAK_NATIVE_REALIZE", "OAK_NATIVE_LOOP_RESULT_HOMES", "OAK_NATIVE_UNROLL_SMALL",
	"OAK_OPT_SKIP", "OAK_OPT_BEAM", "OAK_NATIVE_DUMP", "OAK_VERIFY_ONLY", "OAK_VERIFY_OFF", "OAK_VERIFY_BUDGET",
}

// TestLibraryMarkWhereTheNativeLaneReads lowers the standard library and
// the regression corpus through the native lane, as the instruction census
// does (asm/census/README.md): the program that imports the whole library
// in shards, each case of the corpus the front end accepts as an
// executable is lowered, and the verifier is not asked, so the lane's
// search lowers every candidate and every realization it proposes and
// keeps the plain lowering. It judges the calls where the lane and its
// verifier read them: the checked program, and every body the lane lowers,
// which is the body its verifier judges the lowering against: a
// declaration's body as the checker typed it, a rewritten copy of one with
// the calls a rewrite of the lane wrote into it, a realization the search
// proposes. The count of calls of a compiler-known library without the
// mark is zero, and so is the count of marked calls that are none: a
// marked call whose receiver is a binding, where the checker typed the
// body, and a marked call of a member the library does not have. A failure
// names the program, the function, the call and where the call comes from
// (laneTyped, laneCopied, laneWritten).
//
// It takes minutes, so it runs on request:
//
//	OAK_LIBRARY_MARK=1 go test ./compiler -run '^TestLibraryMarkWhereTheNativeLaneReads$' -count=1 -timeout 60m
func TestLibraryMarkWhereTheNativeLaneReads(t *testing.T) {
	if os.Getenv(envLibraryMark) != "1" {
		t.Skipf("lowers the standard library and the regression corpus through the native lane and runs on request: set %s=1", envLibraryMark)
	}
	tgt := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	for _, name := range libraryMarkLaneSwitches {
		t.Setenv(name, "")
	}
	t.Setenv("OAK_VERIFY_ONLY", "library mark: no function has this name")
	lane := &laneAudit{seen: map[[2]uintptr]bool{}, texts: map[string]bool{}}
	defer asm.ObserveChecked(lane.observe)()
	checked := &libraryCallAudit{}

	// The library as the checker types it, read as `oak vet` reads it and
	// as a build does.
	started := time.Now()
	source, packages := libraryMarkLibrarySource()
	library := New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source}).WithImportsBeforeUse()
	for _, asBuilt := range []bool{false, true} {
		model, err := libraryMarkModel(library, asBuilt)
		if err != nil {
			t.Fatalf("the program that imports the whole library was not checked: %v", err)
		}
		audit := auditLibraryCalls(model.Tree.Root, model.TypeChecker.InstantiatedFunction)
		requireNoLibraryMarkFailure(t, "the library", audit)
		if !asBuilt {
			checked.add(audit)
			for _, call := range audit.moved {
				t.Errorf("the library: a call through a binding is one a stage that read the spelling took for the library's: the stages that ask the mark read the library differently than they did: %s", call)
			}
		}
	}
	// The library through the lane, in shards, so that no lowering holds
	// every body at once (OAK_NATIVE_ONLY=shard:i/n,
	// compiler/native_bodies.go). The shards partition the functions.
	const shards = 4
	for shard := range shards {
		t.Setenv("OAK_NATIVE_ONLY", fmt.Sprintf("shard:%d/%d", shard, shards))
		lane.mu.Lock()
		lane.from, lane.held, lane.seen = "the library", nil, map[[2]uintptr]bool{}
		lane.mu.Unlock()
		if _, err := library.WithTarget(tgt).WithNativeBodies().Check().Get(); err != nil {
			t.Fatalf("the program that imports the whole library was not lowered (shard %d of %d): %v", shard, shards, err)
		}
	}
	t.Setenv("OAK_NATIVE_ONLY", "")
	libraryTime, libraryBodies := time.Since(started), lane.bodies

	// The corpus: each program the front end accepts, lowered as an
	// executable is.
	started = time.Now()
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	lowered, refused := 0, 0
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		// The census leaves out a case that names an array of more than
		// 2^20 elements, which the lane does not lower in the time a test
		// has (asm/census/README.md, "What the census does not see").
		if text, err := os.ReadFile(c.Path); err != nil {
			t.Fatal(err)
		} else if longestLibraryMarkArray(text) > 1<<20 {
			continue
		}
		comp, err := libraryMarkCompilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		lane.mu.Lock()
		lane.from, lane.held, lane.seen, lane.texts = c.Name, nil, map[[2]uintptr]bool{}, map[string]bool{}
		lane.mu.Unlock()
		if tree, err := comp.Parse().Get(); err == nil {
			lane.mu.Lock()
			lane.held = libraryNamesOfPackage(tree.Root)
			lane.mu.Unlock()
		}
		if _, err := comp.WithTarget(tgt).WithNativeBodies().WithEntryReachable().Check().Get(); err != nil {
			refused++
			continue
		}
		lowered++
	}
	corpusTime := time.Since(started)

	lane.mu.Lock()
	defer lane.mu.Unlock()
	for _, call := range lane.unmarked {
		t.Errorf("a call of a compiler-known library carries no mark (ast.CallLibrary) where the native lane reads it: %s", call)
	}
	for _, call := range lane.shadowed {
		t.Errorf("a call that is not the library's carries its mark (ast.CallLibrary) where the native lane reads it: %s", call)
	}
	if lane.bodies == 0 || lane.library == 0 {
		t.Errorf("the observer saw %d bodies and %d calls of a library: the counts show nothing", lane.bodies, lane.library)
	}
	t.Logf("the library, %d packages and the two modules in one program, checked as `oak vet` reads it and as a build does: %d calls of a compiler-known library, each with the mark, and %d through a binding of a library's name; %d bodies lowered in %s",
		packages, checked.library, checked.own, libraryBodies, libraryTime.Round(time.Second))
	t.Logf("the corpus: %d cases lowered and %d not (a gate after the front end's, or the lane, refuses them), %d bodies in %s", lowered, refused, lane.bodies-libraryBodies, corpusTime.Round(time.Second))
	if lane.rewritten == 0 || lane.afterChecker == 0 {
		t.Errorf("the observer saw %d bodies the lane hands its verifier in place of a declaration's and %d calls of a library written after the checker: the counts show nothing about the calls a pass writes", lane.rewritten, lane.afterChecker)
	}
	t.Logf("where the native lane reads: %d bodies it lowers (%d of them a declaration's body as the checker typed it, %d handed to the verifier as its reference in place of a declaration's), with %d calls of a compiler-known library, each with the mark, and %d calls through a binding; %d of the calls of a library were written after the checker, by the lane's rewrites and the realization search, and marked where they were written",
		lane.bodies, lane.typed, lane.rewritten, lane.library, lane.own, lane.afterChecker)
}

// longestLibraryMarkArray is the largest number a source writes between
// brackets: the length of an array type, or an index below one.
func longestLibraryMarkArray(source []byte) uint64 {
	longest := uint64(0)
	for i := 0; i < len(source); i++ {
		if source[i] != '[' {
			continue
		}
		j, value, digits := i+1, uint64(0), 0
		for ; j < len(source) && (source[j] == '_' || source[j] == ' ' || (source[j] >= '0' && source[j] <= '9')); j++ {
			if source[j] >= '0' && source[j] <= '9' {
				if value > (1<<63)/10 {
					return ^uint64(0)
				}
				value = value*10 + uint64(source[j]-'0')
				digits++
			}
		}
		if digits > 0 && j < len(source) && source[j] == ']' {
			longest = max(longest, value)
		}
	}
	return longest
}

// A realization is written by the search and parsed, and the checker never
// types it (compiler/native_realize.go): its calls of the arm64 instruction
// functions carry the mark all the same, because the search sets it where
// it writes them. The function in force for a realized callee is its
// realization, and that is what a caller's verdict reads.
func TestRealizationCallsCarryTheMark(t *testing.T) {
	t.Setenv("OAKPROOFCACHE", t.TempDir())
	t.Setenv("OAK_VERIFY_CACHE", "")
	model, infos := lowerWithInfos(t, "realized.oak", strings.ReplaceAll(realizationCachedProgram, "MASK", "0x33333333"))
	if !strings.Contains(infos, "native backend: ones is realized as arm64.cnt32(v)") {
		t.Fatalf("ones was not realized, so the test shows nothing:\n%s", infos)
	}
	declared := functionNamed(t, model.Tree.Root, "ones")
	realizations := 0
	for _, fn := range model.AsmFunctions {
		inForce := fn.Callees["ones"]
		if inForce == nil || inForce == declared {
			continue
		}
		realizations++
		audit := auditLibraryCallsOf(inForce, nil, nil, func(*ast.InvocationExpression) string {
			return "in the realization that stands for ones (compiler/native_realize.go)"
		})
		requireNoLibraryMarkFailure(t, fn.Name, audit)
		if audit.library != 1 {
			t.Errorf("%s: the realization of ones holds %d marked calls of the library, want the one arm64.cnt32(v): %s", fn.Name, audit.library, inForce.Body.String())
		}
	}
	if realizations == 0 {
		t.Fatalf("no lowered body has the realization of ones in force, so the test shows nothing:\n%s", infos)
	}
}

// The search writes `arm64.` for the library whatever the function's
// parameters are called: under a parameter named `arm64` the realization
// is still the instruction of the parameter, and the mark says so where the
// spelling of the receiver would find the parameter.
func TestRealizationUnderAParameterNamedLikeTheLibrary(t *testing.T) {
	tree, err := New().WithSource("shape.oak", "f: (arm64: u32): u32 = arm64.cnt32(arm64) + arm64.no_such(arm64)\n").Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	body := functionNamed(t, tree.Root, "f")
	markRealizationCalls(body.Body)
	marked, unmarked := 0, 0
	walkSyntax(reflect.ValueOf(body.Body), func(node any) bool {
		if call, isCall := node.(*ast.InvocationExpression); isCall {
			if call.CheckedBinding == ast.CallLibrary {
				marked++
			} else {
				unmarked++
			}
		}
		return true
	})
	// The instruction function is marked; a member the catalog lacks is
	// not, as the checker marks none.
	if marked != 1 || unmarked != 1 {
		t.Errorf("%d marked and %d unmarked calls, want 1 and 1", marked, unmarked)
	}
}

// libraryMarkMappedProgram holds a map the native lane vectorizes: the
// lane lowers a copy of bump's body in which the loop runs a vector a trip
// (nativegen/vector_map.go). The copy holds the body's call of arm64.rev32
// and the calls of simd the rewrite wrote.
const libraryMarkMappedProgram = `
bump: (v: [*]u32, k: u32) -> () {
  m: u32 = arm64.rev32(k)
  n: u32 = len(v)
  i: u32 = u32(0)
  while i < n {
    v[i] = (v[i] ^ m) + u32(1)
    i = i + u32(1)
  }
}

main: (): i32 {
  a: [8]u32 = [1, 2, 3, 4, 5, 6, 7, 8]
  bump(span(&a), u32(0))
  a[0] == u32(2) && a[7] == u32(9) ? 42 | 1
}
`

// libraryMarkMappedBump lowers libraryMarkMappedProgram and returns bump as
// the lane lowered it, with the rewritten body it hands the verifier.
func libraryMarkMappedBump(t *testing.T) *asm.Function {
	t.Helper()
	t.Setenv("OAKPROOFCACHE", t.TempDir())
	t.Setenv("OAK_VERIFY_CACHE", "")
	model, infos := lowerWithInfos(t, "mapped.oak", libraryMarkMappedProgram)
	for _, fn := range model.AsmFunctions {
		if fn.Name == "bump" && fn.Signature != nil && fn.Body != nil {
			return fn
		}
	}
	t.Fatalf("bump carries no rewritten body, so the test shows nothing:\n%s", infos)
	return nil
}

// The audit of the native lane names where a call without the mark comes
// from: a copy of a call of the function's own body that lost the mark, or
// a call a pass wrote after the checker and did not mark. The body the
// lane lowers for a vectorized map holds both kinds, each with the mark;
// the marks are then cleared on it, as a pass that dropped them would
// leave them.
func TestTheLaneAuditNamesWhereAnUnmarkedCallComesFrom(t *testing.T) {
	bump := libraryMarkMappedBump(t)
	lane := &laneAudit{from: "mapped", seen: map[[2]uintptr]bool{}, texts: map[string]bool{}}
	lane.observe(bump, true)
	if len(lane.unmarked) != 0 || len(lane.shadowed) != 0 || lane.bodies != 1 || lane.typed != 0 || lane.rewritten != 1 || lane.afterChecker == 0 {
		t.Fatalf("the body the lane lowers for bump: %d bodies, %d of them as the checker typed it, %d handed to the verifier, %d calls written after the checker, failures %v %v; want the one rewritten body, with calls the rewrite wrote and no failure", lane.bodies, lane.typed, lane.rewritten, lane.afterChecker, lane.unmarked, lane.shadowed)
	}
	walkSyntax(reflect.ValueOf(bump.Signature.Body), func(node any) bool {
		if call, isCall := node.(*ast.InvocationExpression); isCall && call.CheckedBinding == ast.CallLibrary {
			call.CheckedBinding = ast.CallUnresolved
		}
		return true
	})
	lane = &laneAudit{from: "mapped", seen: map[[2]uintptr]bool{}, texts: map[string]bool{}}
	lane.observe(bump, true)
	copied, written := 0, 0
	for _, failure := range lane.unmarked {
		switch {
		case !strings.HasPrefix(failure, "mapped: bump: "):
			t.Errorf("the failure does not name the program and the function: %s", failure)
		case strings.Contains(failure, "arm64.rev32") && strings.HasSuffix(failure, laneCopied):
			copied++
		case strings.Contains(failure, "simd.") && strings.HasSuffix(failure, laneWritten):
			written++
		default:
			t.Errorf("the failure does not say where the call comes from: %s", failure)
		}
	}
	if copied != 1 || written == 0 {
		t.Errorf("%d failures name a copy of the body's call and %d a call written after the checker, want 1 and the calls of simd; the failures: %v", copied, written, lane.unmarked)
	}
}

// A call of the library that a rewrite copies carries the mark where it
// lands, and one that a rewrite writes is marked where it is written. The
// source inliner expands a helper before the program is checked, so the
// checker types the copy in the caller. The native lane rewrites a checked
// body: it copies the body, which keeps what the checker wrote on each
// call (nativegen's cloneNode), and marks the calls of `simd` it writes
// into the copy.
func TestACopiedLibraryCallCarriesTheMark(t *testing.T) {
	const source = `
flip: (x: u32): u32 = arm64.rev32(x) + u32(1)

twice: (x: u32): u32 = flip(flip(x))

main: (): i32 = twice(u32(41)) == u32(16777258) ? 42 | 1
`
	t.Run("the source inliner", func(t *testing.T) {
		model, err := libraryMarkModel(New().WithSource("copied.oak", source), true)
		if err != nil {
			t.Fatal(err)
		}
		if len(model.Optimizations.Remarks) == 0 {
			t.Fatal("the source inliner expanded nothing, so the test shows nothing")
		}
		audit := auditLibraryCalls(model.Tree.Root, model.TypeChecker.InstantiatedFunction)
		requireNoLibraryMarkFailure(t, "as a build reads it", audit)
		// The helper's own call, and a copy for each call of the helper
		// that was expanded.
		if audit.library < 2 {
			t.Errorf("%d calls of the library in the expanded program, want the helper's and its copies", audit.library)
		}
	})
	t.Run("the native lane's rewrite", func(t *testing.T) {
		bump := libraryMarkMappedBump(t)
		audit := auditLibraryCallsOf(bump.Signature, bump.Body, nil, func(*ast.InvocationExpression) string {
			return "in the rewritten body the native lane hands its verifier"
		})
		requireNoLibraryMarkFailure(t, "bump", audit)
		copied, written := 0, 0
		for place := range audit.written {
			switch {
			case strings.Contains(place, "arm64.rev32"):
				copied++
			case strings.Contains(place, "simd."):
				written++
			}
		}
		if copied != 1 || written == 0 {
			t.Errorf("the rewritten body of bump holds %d calls of arm64.rev32 and %d of simd, each with the mark; want the one copy of the body's call and the calls the vectorization wrote:\n%s", copied, written, bump.Body.String())
		}
	})
}
