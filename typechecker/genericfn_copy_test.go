package typechecker

import (
	"fmt"
	goast "go/ast"
	goparser "go/parser"
	gotoken "go/token"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// The guard of the copy a specialization is made from (genericfn.go).
//
// The specialization of `drop[T]: (x: T, n: u32): () { _ = keep(n) }` lost
// the discard of its statement, because the copy named the fields of each
// node it rebuilt and `Discard` was not among them. Ten more marks were
// lost or left unsubstituted the same way. These tests hold the copy by
// reflection over the syntax tree's own types, so they fail when a field
// is added to a node and the copy does not carry it:
//
//   - TestSpecializationCopyCoversItsCases: the node kinds listed here are
//     the kinds genericfn.go has a case for.
//   - TestSpecializationCopyCarriesEveryField: a node with every field set,
//     copied with nothing to substitute, is equal to the original.
//   - TestSpecializationCopySharesNothing: the copy and the original have
//     no node, slice or map in common.
//   - TestSpecializationCopySubstitutesEveryType: every place that holds an
//     expression or names a type is substituted, and the template is not
//     touched.
//   - TestSpecializedDeclarationFieldsAreAccountedFor: the declaration, the
//     one node not copied whole, has a stated disposition for each field.

var (
	specializedStatements = []ast.Statement{
		&ast.VariableDeclaration{}, &ast.AssignmentStatement{}, &ast.IndexAssignmentStatement{},
		&ast.ExpressionStatement{}, &ast.WhileStatement{}, &ast.UnsafeBlock{}, &ast.BlockStatement{},
		&ast.BreakStatement{}, &ast.DeferStatement{},
	}
	specializedExpressions = []ast.Expression{
		&ast.Identifier{}, &ast.IntegerLiteral{}, &ast.FloatLiteral{}, &ast.StringLiteral{}, &ast.Boolean{},
		&ast.FieldAccessorExpression{}, &ast.PrefixExpression{}, &ast.InfixExpression{}, &ast.IndexExpression{},
		&ast.InvocationExpression{}, &ast.MatchExpression{}, &ast.VariantExpression{}, &ast.BlockExpression{},
		&ast.SliceExpression{}, &ast.RecordLiteral{}, &ast.ArrayLiteral{}, &ast.FunctionLiteral{},
		&ast.QuantifierExpression{},
	}
	specializedPatterns = []ast.Pattern{
		&ast.WildcardPattern{}, &ast.BindingPattern{}, &ast.LiteralPattern{}, &ast.VariantPattern{},
	}
	// The kinds a type expression is made of (SubstituteTypeAST, ownedType).
	specializedTypes = []ast.Expression{
		&ast.Identifier{}, &ast.IntegerLiteral{}, &ast.IndexExpression{}, &ast.InfixExpression{},
		&ast.FunctionTypeExpression{},
	}
)

// typeNameFields are the identifiers that hold a type by name. Every other
// identifier field is a name the program binds: a variable, a field, a
// variant.
var typeNameFields = map[string]bool{
	"RecordLiteral.TypeName":         true,
	"VariantExpression.TypeName":     true,
	"VariantPattern.TypeName":        true,
	"ReturnFieldContext.Constructor": true,
}

// holdsNoType are the node kinds with no place for an expression or a
// type: leaves, and an accessor, whose field is a name.
var holdsNoType = map[string]bool{
	"statement BreakStatement": true, "pattern WildcardPattern": true,
	"expression IntegerLiteral": true, "expression FloatLiteral": true, "expression StringLiteral": true,
	"expression Boolean": true, "expression FieldAccessorExpression": true, "type IntegerLiteral": true,
}

// specializedDeclarationFields states, for each field of a function
// declaration, what its specialization does with it. A field of
// ast.FunctionStatement that is not listed fails
// TestSpecializedDeclarationFieldsAreAccountedFor: decide it here and in
// substituteFunctionAST.
//
// "carried" is copied as it is, "rebuilt" is copied through the
// substitution, and anything else is the reason the instance does not have
// it. No template reaches an instance with a receiver, a theorem, an
// operator, an export or an extern: the declaration itself is refused or
// is no template. Kernel, Dispatch and Laws are declared by templates that
// do instantiate; what an instance should do with them is open (the pull
// request that added this table lists the programs).
var specializedDeclarationFields = map[string]string{
	"BaseNode":        "the comments around the declaration are the template's",
	"Token":           "carried",
	"EndToken":        "carried",
	"TypeParams":      "an instance has no type parameters",
	"Receiver":        "a method is not a template (CheckProgram, checkFunctionStatement)",
	"Name":            "the instance's symbol, at the template's name",
	"Parameters":      "rebuilt",
	"ReturnType":      "rebuilt",
	"Body":            "rebuilt",
	"Theorem":         "a generic theorem is refused (OAK-V0001)",
	"Invariant":       "a generic invariant is a generic theorem, refused (OAK-V0001)",
	"ProtocolProof":   "set by the protocol projection, on declarations it writes",
	"ExternSymbol":    "a generic extern is refused",
	"AsmBacked":       "set by the compilation for a declaration an asm unit backs",
	"AsmArch":         "set with AsmBacked",
	"NativeBacked":    "set by the native backend, after checking",
	"Exported":        "an instance is not part of its package's exported surface (docs/spec/92-ffi.md section 2.9)",
	"Opaque":          "as Exported",
	"Kernel":          "a generic kernel is refused (OAK-T1008)",
	"Operator":        "a generic operator is refused",
	"ExportSymbol":    "export of a generic template is refused (OAK-F0109)",
	"Effects":         "rebuilt",
	"EffectsDeclared": "carried",
	"Forbids":         "rebuilt",
	"Laws":            "laws on a generic function are refused (OAK-T1008)",
	"Dispatch":        "dispatch on a generic function is refused (OAK-T1008)",
	"Lowering":        "set by the protocol projection only",
}

func nodeKind(node any) string {
	return strings.TrimPrefix(reflect.TypeOf(node).String(), "*ast.")
}

// TestSpecializationCopyCoversItsCases reads genericfn.go and compares the
// node kinds each copy function has a case for with the kinds the tests
// below exercise, in both directions.
func TestSpecializationCopyCoversItsCases(t *testing.T) {
	file, err := goparser.ParseFile(gotoken.NewFileSet(), "genericfn.go", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	cases := map[string]map[string]bool{}
	for _, decl := range file.Decls {
		fn, isFunc := decl.(*goast.FuncDecl)
		if !isFunc || fn.Body == nil {
			continue
		}
		found := map[string]bool{}
		goast.Inspect(fn.Body, func(n goast.Node) bool {
			clause, isClause := n.(*goast.CaseClause)
			if !isClause {
				return true
			}
			for _, expr := range clause.List {
				star, isStar := expr.(*goast.StarExpr)
				if !isStar {
					continue
				}
				if sel, isSel := star.X.(*goast.SelectorExpr); isSel {
					if pkg, isIdent := sel.X.(*goast.Ident); isIdent && pkg.Name == "ast" {
						found[sel.Sel.Name] = true
					}
				}
			}
			return true
		})
		// The copy of one expression has a function of its name beside
		// the method, for a caller without a function to specialize.
		if cases[fn.Name.Name] == nil {
			cases[fn.Name.Name] = map[string]bool{}
		}
		for kind := range found {
			cases[fn.Name.Name][kind] = true
		}
	}
	kinds := func(nodes any) map[string]bool {
		out := map[string]bool{}
		list := reflect.ValueOf(nodes)
		for i := 0; i < list.Len(); i++ {
			out[nodeKind(list.Index(i).Interface())] = true
		}
		return out
	}
	for function, listed := range map[string]map[string]bool{
		"substituteStmt":    kinds(specializedStatements),
		"substituteExpr":    kinds(specializedExpressions),
		"substitutePattern": kinds(specializedPatterns),
		"ownedType":         kinds(specializedTypes),
	} {
		handled, present := cases[function]
		if !present {
			t.Errorf("genericfn.go has no function %s", function)
			continue
		}
		for kind := range handled {
			if !listed[kind] {
				t.Errorf("%s has a case for *ast.%s, which this test does not exercise: add it to the list", function, kind)
			}
		}
		for kind := range listed {
			if !handled[kind] {
				t.Errorf("this test lists *ast.%s, and %s has no case for it", kind, function)
			}
		}
	}
}

// populator builds syntax in which every field of every node has a value
// of its own, so a field the copy drops, shares or leaves unsubstituted
// shows. With typeParameter set, every expression and every type name is
// the identifier `T`.
type populator struct {
	next          int
	typeParameter bool
	// plain leaves the comments around a node unset: the substitution of
	// a type expression (SubstituteTypeAST) rebuilds its nodes without
	// them, and a comment inside a type is the formatter's.
	plain bool
}

func (p *populator) number() int {
	p.next++
	return p.next
}

func (p *populator) token() token.Token {
	n := p.number()
	return token.Token{
		SemanticContext: "pkg#file.oak", TokenKind: token.IDENT, Literal: fmt.Sprintf("tok%d", n),
		Line: n, Column: n + 1, EndLine: n, EndColumn: n + 2, ByteStart: n, ByteEnd: n + 1,
	}
}

func (p *populator) leaf() *ast.Identifier {
	name := fmt.Sprintf("leaf%d", p.number())
	if p.typeParameter {
		name = "T"
	}
	return &ast.Identifier{Token: p.token(), Value: name}
}

var (
	tokenType      = reflect.TypeOf(token.Token{})
	identifierType = reflect.TypeOf(&ast.Identifier{})
	expressionType = reflect.TypeOf((*ast.Expression)(nil)).Elem()
	statementType  = reflect.TypeOf((*ast.Statement)(nil)).Elem()
	patternType    = reflect.TypeOf((*ast.Pattern)(nil)).Elem()
)

// fill sets v, which is addressable, to a value with every field set. path
// names the field for typeNameFields.
func (p *populator) fill(v reflect.Value, path string, depth int) {
	if depth > 8 {
		panic("populator: the syntax types nest deeper than a specialization's nodes do: " + path)
	}
	switch v.Kind() {
	case reflect.Bool:
		v.SetBool(true)
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		// Small, so a named constant type (IndexTypeForm) stays in range.
		v.SetInt(int64(p.number()%3 + 1))
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64:
		v.SetUint(uint64(p.number()%3 + 1))
	case reflect.Float32, reflect.Float64:
		v.SetFloat(float64(p.number()) + 0.5)
	case reflect.String:
		v.SetString(fmt.Sprintf("text%d", p.number()))
	case reflect.Struct:
		if v.Type() == tokenType {
			v.Set(reflect.ValueOf(p.token()))
			return
		}
		for i := 0; i < v.NumField(); i++ {
			field := v.Type().Field(i)
			if field.IsExported() && !field.Anonymous {
				p.fill(v.Field(i), v.Type().Name()+"."+field.Name, depth+1)
			}
		}
		// The trivia a node carries (ast.BaseNode) is set through the node.
		if v.CanAddr() && !p.plain {
			if node, isNode := v.Addr().Interface().(ast.Node); isNode {
				node.SetLeadingTrivia([]token.Token{p.token()})
				node.SetTrailingTrivia([]token.Token{p.token()})
			}
		}
	case reflect.Pointer:
		if v.Type() == identifierType {
			name := &ast.Identifier{Token: p.token(), Value: fmt.Sprintf("name%d", p.number())}
			if p.typeParameter && typeNameFields[path] {
				name.Value = "T"
			}
			v.Set(reflect.ValueOf(name))
			return
		}
		v.Set(reflect.New(v.Type().Elem()))
		p.fill(v.Elem(), path, depth+1)
	case reflect.Interface:
		switch v.Type() {
		case expressionType:
			v.Set(reflect.ValueOf(p.leaf()))
		case statementType:
			// A statement that holds an expression, so a node that holds
			// statements is seen to substitute through them.
			v.Set(reflect.ValueOf(&ast.ExpressionStatement{Token: p.token(), Expression: p.leaf(), Discard: true}))
		case patternType:
			v.Set(reflect.ValueOf(&ast.WildcardPattern{Token: p.token()}))
		default:
			panic("populator: no value for the interface " + v.Type().String() + " at " + path)
		}
	case reflect.Slice:
		v.Set(reflect.MakeSlice(v.Type(), 1, 1))
		p.fill(v.Index(0), path, depth+1)
	case reflect.Map:
		v.Set(reflect.MakeMap(v.Type()))
		key, value := reflect.New(v.Type().Key()).Elem(), reflect.New(v.Type().Elem()).Elem()
		p.fill(key, path, depth+1)
		p.fill(value, path, depth+1)
		v.SetMapIndex(key, value)
	default:
		panic("populator: no value for " + v.Type().String() + " at " + path)
	}
}

// node returns a populated node of the prototype's kind.
func (p *populator) node(prototype any) any {
	built := reflect.New(reflect.TypeOf(prototype).Elem())
	p.fill(built.Elem(), "", 0)
	switch node := built.Interface().(type) {
	case *ast.RecordLiteral:
		// The two views of a record literal's fields name the same fields.
		node.Fields = map[string]ast.Expression{node.FieldOrder[0].Name: node.FieldOrder[0].Value}
	case *ast.FunctionLiteral:
		// The two lists of a typed literal's parameters hold the same
		// names, as the parser builds them.
		node.Arguments = []*ast.Identifier{node.Parameters[0].Name}
	case *ast.Identifier:
		if p.typeParameter {
			node.Value = "T"
		}
	}
	return built.Interface()
}

// specializedCopies yields, for every node kind the copy rebuilds, a
// populated node and what the copy made of it under bindings.
func specializedCopies(t *testing.T, typeParameter bool, bindings map[string]ast.Expression, visit func(kind string, original, reference, copied any, ok bool)) {
	t.Helper()
	// Two populators that count alike build two equal trees: one is
	// copied, the other shows that the copy left it as it was.
	plain := false
	build := func(prototype any) (any, any) {
		first, second := &populator{typeParameter: typeParameter, plain: plain}, &populator{typeParameter: typeParameter, plain: plain}
		return first.node(prototype), second.node(prototype)
	}
	for _, prototype := range specializedStatements {
		original, reference := build(prototype)
		copied, ok := (&specialization{bindings: bindings}).substituteStmt(original.(ast.Statement))
		visit("statement "+nodeKind(prototype), original, reference, copied, ok)
	}
	for _, prototype := range specializedExpressions {
		original, reference := build(prototype)
		copied, ok := (&specialization{bindings: bindings}).substituteExpr(original.(ast.Expression))
		visit("expression "+nodeKind(prototype), original, reference, copied, ok)
	}
	for _, prototype := range specializedPatterns {
		original, reference := build(prototype)
		copied, ok := (&specialization{bindings: bindings}).substitutePattern(original.(ast.Pattern))
		visit("pattern "+nodeKind(prototype), original, reference, copied, ok)
	}
	plain = true
	for _, prototype := range specializedTypes {
		original, reference := build(prototype)
		copied, ok := (&specialization{bindings: bindings}).substituteType(original.(ast.Expression))
		visit("type "+nodeKind(prototype), original, reference, copied, ok)
	}
}

// firstDifference names the first field in which two values differ.
func firstDifference(a, b reflect.Value, path string) string {
	if !a.IsValid() || !b.IsValid() {
		if a.IsValid() != b.IsValid() {
			return path
		}
		return ""
	}
	if a.Type() != b.Type() {
		return fmt.Sprintf("%s (%s, %s)", path, a.Type(), b.Type())
	}
	switch a.Kind() {
	case reflect.Pointer, reflect.Interface:
		if a.IsNil() || b.IsNil() {
			if a.IsNil() != b.IsNil() {
				return path
			}
			return ""
		}
		return firstDifference(a.Elem(), b.Elem(), path)
	case reflect.Struct:
		for i := 0; i < a.NumField(); i++ {
			name := a.Type().Field(i).Name
			if !a.Type().Field(i).IsExported() {
				if !reflect.DeepEqual(reflect.ValueOf(fmt.Sprint(a.Field(i))).Interface(), reflect.ValueOf(fmt.Sprint(b.Field(i))).Interface()) {
					return path + "." + name
				}
				continue
			}
			if difference := firstDifference(a.Field(i), b.Field(i), path+"."+name); difference != "" {
				return difference
			}
		}
		return ""
	case reflect.Slice:
		if a.Len() != b.Len() || a.IsNil() != b.IsNil() {
			return path
		}
		for i := 0; i < a.Len(); i++ {
			if difference := firstDifference(a.Index(i), b.Index(i), fmt.Sprintf("%s[%d]", path, i)); difference != "" {
				return difference
			}
		}
		return ""
	case reflect.Map:
		if a.Len() != b.Len() || a.IsNil() != b.IsNil() {
			return path
		}
		for _, key := range a.MapKeys() {
			if difference := firstDifference(a.MapIndex(key), b.MapIndex(key), fmt.Sprintf("%s[%v]", path, key)); difference != "" {
				return difference
			}
		}
		return ""
	}
	if !reflect.DeepEqual(a.Interface(), b.Interface()) {
		return path
	}
	return ""
}

// A node with every field set, copied with nothing to substitute, is the
// node again: no field is dropped. This is what fails when a field is
// added to one of these nodes and the copy names its fields one by one.
func TestSpecializationCopyCarriesEveryField(t *testing.T) {
	specializedCopies(t, false, map[string]ast.Expression{}, func(kind string, original, reference, copied any, ok bool) {
		if !ok {
			t.Errorf("%s: the copy failed", kind)
			return
		}
		if !reflect.DeepEqual(original, copied) {
			t.Errorf("%s: the copy differs from the node at %s", kind, firstDifference(reflect.ValueOf(original), reflect.ValueOf(copied), nodeKind(original)))
		}
		if !reflect.DeepEqual(original, reference) {
			t.Errorf("%s: the copy changed the template at %s", kind, firstDifference(reflect.ValueOf(reference), reflect.ValueOf(original), nodeKind(original)))
		}
	})
}

// identities collects what two trees could share: every pointer, and the
// storage of every slice and map, reached through exported fields. The
// trivia of a node (ast.BaseNode) is not exported and not collected: it is
// a list of tokens nothing writes, and the stamping of an instance does not
// reach it.
func identities(v reflect.Value, path string, into map[uintptr]string) {
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		into[v.Pointer()] = path
		identities(v.Elem(), path, into)
	case reflect.Interface:
		if !v.IsNil() {
			identities(v.Elem(), path, into)
		}
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			if field := v.Type().Field(i); field.IsExported() && !field.Anonymous {
				identities(v.Field(i), path+"."+field.Name, into)
			}
		}
	case reflect.Slice:
		if v.Len() > 0 {
			into[v.Pointer()] = path
		}
		for i := 0; i < v.Len(); i++ {
			identities(v.Index(i), fmt.Sprintf("%s[%d]", path, i), into)
		}
	case reflect.Map:
		if v.IsNil() {
			return
		}
		into[v.Pointer()] = path
		for _, key := range v.MapKeys() {
			identities(v.MapIndex(key), fmt.Sprintf("%s[%v]", path, key), into)
		}
	}
}

// shared lists the places of copied that are places of original as well.
func shared(original, copied any) []string {
	theirs, ours := map[uintptr]string{}, map[uintptr]string{}
	identities(reflect.ValueOf(original), nodeKind(original), theirs)
	identities(reflect.ValueOf(copied), nodeKind(copied), ours)
	var both []string
	for identity, path := range ours {
		if at, alsoTheirs := theirs[identity]; alsoTheirs {
			both = append(both, path+" is the template's "+at)
		}
	}
	sort.Strings(both)
	return both
}

// The copy shares no node with what it was copied from. The tokens of an
// instance are stamped with its name; a node two instances share is stamped
// for the last one, so a diagnostic there lost its file and a declaration
// was judged in the wrong package. This is what fails when a field that
// holds syntax is added to one of these nodes and the copy does not
// rebuild it.
func TestSpecializationCopySharesNothing(t *testing.T) {
	specializedCopies(t, false, map[string]ast.Expression{}, func(kind string, original, reference, copied any, ok bool) {
		if !ok {
			t.Errorf("%s: the copy failed", kind)
			return
		}
		for _, place := range shared(original, copied) {
			t.Errorf("%s: %s", kind, place)
		}
	})
}

// identifiersNamed counts the identifiers spelled name under v.
func identifiersNamed(v reflect.Value, name string) int {
	count := 0
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() {
			return 0
		}
		if identifier, isIdentifier := v.Interface().(*ast.Identifier); isIdentifier && identifier.Value == name {
			count++
		}
		count += identifiersNamed(v.Elem(), name)
	case reflect.Interface:
		if !v.IsNil() {
			count += identifiersNamed(v.Elem(), name)
		}
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			if field := v.Type().Field(i); field.IsExported() && !field.Anonymous {
				count += identifiersNamed(v.Field(i), name)
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			count += identifiersNamed(v.Index(i), name)
		}
	case reflect.Map:
		for _, key := range v.MapKeys() {
			count += identifiersNamed(v.MapIndex(key), name)
		}
	}
	return count
}

// Every expression a node holds and every type it names is substituted:
// with `T` in each such place and T bound to u8, no `T` is left in the
// copy and as many `u8` stand in it, at the positions the `T`s had, while
// the template still says `T`. A typed array literal kept its `[2]T`, a
// record literal its constructor `T`, and a pattern its `T.Variant` and
// the annotation of a `try` binding.
func TestSpecializationCopySubstitutesEveryType(t *testing.T) {
	bindings := map[string]ast.Expression{"T": &ast.Identifier{Value: "u8"}}
	specializedCopies(t, true, bindings, func(kind string, original, reference, copied any, ok bool) {
		if !ok {
			t.Errorf("%s: the copy failed", kind)
			return
		}
		parameters := identifiersNamed(reflect.ValueOf(original), "T")
		if (parameters == 0) != holdsNoType[kind] {
			t.Errorf("%s: the populated node names %d type parameters; holdsNoType says %v", kind, parameters, holdsNoType[kind])
		}
		if left := identifiersNamed(reflect.ValueOf(copied), "T"); left != 0 {
			t.Errorf("%s: %d of %d type parameters are left in the copy", kind, left, parameters)
		}
		if arguments := identifiersNamed(reflect.ValueOf(copied), "u8"); arguments != parameters {
			t.Errorf("%s: %d arguments stand where %d type parameters stood", kind, arguments, parameters)
		}
		if !reflect.DeepEqual(original, reference) {
			t.Errorf("%s: the substitution changed the template at %s", kind, firstDifference(reflect.ValueOf(reference), reflect.ValueOf(original), nodeKind(original)))
		}
		for _, place := range shared(original, copied) {
			t.Errorf("%s: %s", kind, place)
		}
		binding := bindings["T"].(*ast.Identifier)
		if binding.Token.Line != 0 || binding.Value != "u8" {
			t.Errorf("%s: the substitution wrote to the argument's spelling", kind)
		}
		// The spelling is one node for the whole instantiation: a place
		// that held it would share it with every other.
		ours := map[uintptr]string{}
		identities(reflect.ValueOf(copied), nodeKind(copied), ours)
		if path, held := ours[reflect.ValueOf(binding).Pointer()]; held {
			t.Errorf("%s: %s is the argument's spelling itself", kind, path)
		}
	})
}

// An argument the source writes as an application has a copy of its own in
// every place it stands, positioned where the type parameter was written.
// Where the syntax holds a type by one name (the constructor of a record
// literal, the type of a variant), an application has no spelling, and the
// instantiation fails closed.
func TestSpecializationCopyOfAnAppliedArgument(t *testing.T) {
	application := func() ast.Expression {
		return &ast.IndexExpression{TypeForm: ast.IndexGenericType, Left: &ast.Identifier{Value: "Box"}, Index: &ast.Identifier{Value: "u8"}}
	}
	bindings := map[string]ast.Expression{"T": application()}
	named := map[string]bool{
		"expression RecordLiteral": true, "expression VariantExpression": true, "pattern VariantPattern": true,
		// The return lowering's record of a field names the literal's constructor.
		"statement VariableDeclaration": true,
	}
	specializedCopies(t, true, bindings, func(kind string, original, reference, copied any, ok bool) {
		if named[kind] {
			if ok {
				t.Errorf("%s: an application was accepted where the syntax holds a type by one name", kind)
			}
			return
		}
		if !ok {
			t.Errorf("%s: the copy failed", kind)
			return
		}
		if left := identifiersNamed(reflect.ValueOf(copied), "T"); left != 0 {
			t.Errorf("%s: %d type parameters are left in the copy", kind, left)
		}
		spelling := map[uintptr]string{}
		identities(reflect.ValueOf(bindings["T"]), "the argument's spelling", spelling)
		ours := map[uintptr]string{}
		identities(reflect.ValueOf(copied), nodeKind(copied), ours)
		for identity, path := range ours {
			if _, isSpelling := spelling[identity]; isSpelling {
				t.Errorf("%s: %s is the argument's spelling itself, which every other place it stands in shares", kind, path)
			}
		}
		var unplaced func(v reflect.Value, path string)
		unplaced = func(v reflect.Value, path string) {
			switch v.Kind() {
			case reflect.Pointer, reflect.Interface:
				if !v.IsNil() {
					unplaced(v.Elem(), path)
				}
			case reflect.Struct:
				if v.Type() == tokenType {
					if v.Interface().(token.Token).Line <= 0 {
						t.Errorf("%s: the token at %s has no position", kind, path)
					}
					return
				}
				for i := 0; i < v.NumField(); i++ {
					if field := v.Type().Field(i); field.IsExported() && !field.Anonymous {
						unplaced(v.Field(i), path+"."+field.Name)
					}
				}
			case reflect.Slice:
				for i := 0; i < v.Len(); i++ {
					unplaced(v.Index(i), fmt.Sprintf("%s[%d]", path, i))
				}
			case reflect.Map:
				for _, key := range v.MapKeys() {
					unplaced(v.MapIndex(key), fmt.Sprintf("%s[%v]", path, key))
				}
			}
		}
		unplaced(reflect.ValueOf(copied), nodeKind(copied))
	})
	if !reflect.DeepEqual(bindings["T"], application()) {
		t.Errorf("the substitution wrote to the argument's spelling")
	}
}

// A type parameter that is the whole type of a position leaves the
// argument's spelling there, which a compiler pass built: it takes the
// place the parameter was written at, so a diagnostic about the type has
// one (`slot: T` at Marker used to be reported without a line).
func TestSpecializedTypeStandsWhereItWasWritten(t *testing.T) {
	written := token.Token{SemanticContext: "pkg#file.oak", TokenKind: token.IDENT, Literal: "T", Line: 4, Column: 9, EndLine: 4, EndColumn: 10, ByteStart: 40, ByteEnd: 41}
	bindings := map[string]ast.Expression{"T": &ast.Identifier{Value: "Marker"}}
	whole, ok := (&specialization{bindings: bindings}).substituteType(&ast.Identifier{Token: written, Value: "T"})
	if !ok {
		t.Fatal("the substitution failed")
	}
	if got := whole.(*ast.Identifier); got.Value != "Marker" || got.Token.Line != 4 || got.Token.Column != 9 || got.Token.SemanticContext != "pkg#file.oak" {
		t.Errorf("the type is %s at %d:%d in %q, want Marker at 4:9 in pkg#file.oak", got.Value, got.Token.Line, got.Token.Column, got.Token.SemanticContext)
	}
	bracket := written
	bracket.Literal, bracket.Column = "[", 6
	element, ok := (&specialization{bindings: bindings}).substituteType(&ast.IndexExpression{Token: bracket, TypeForm: ast.IndexArrayType, Left: &ast.IntegerLiteral{Token: written, Value: 2}, Index: &ast.Identifier{Token: written, Value: "T"}})
	if !ok {
		t.Fatal("the substitution failed")
	}
	if got := element.(*ast.IndexExpression).Index.(*ast.Identifier); got.Value != "Marker" || got.Token.Line != 4 || got.Token.Column != 6 {
		t.Errorf("the element is %s at %d:%d, want Marker at the array type, 4:6", got.Value, got.Token.Line, got.Token.Column)
	}
}

// The declaration is the one node the specialization does not copy whole.
// Every field of ast.FunctionStatement has a disposition in
// specializedDeclarationFields, and the copy does what the table says.
func TestSpecializedDeclarationFieldsAreAccountedFor(t *testing.T) {
	declaration := reflect.TypeOf(ast.FunctionStatement{})
	for i := 0; i < declaration.NumField(); i++ {
		if name := declaration.Field(i).Name; specializedDeclarationFields[name] == "" {
			t.Errorf("ast.FunctionStatement.%s has no disposition: say in specializedDeclarationFields whether a specialization carries it, rebuilds it, or why it does not have it, and make substituteFunctionAST do so", name)
		}
	}
	for name := range specializedDeclarationFields {
		if _, present := declaration.FieldByName(name); !present {
			t.Errorf("specializedDeclarationFields lists %s, which ast.FunctionStatement does not have", name)
		}
	}

	template := (&populator{}).node(&ast.FunctionStatement{}).(*ast.FunctionStatement)
	reference := (&populator{}).node(&ast.FunctionStatement{}).(*ast.FunctionStatement)
	instance, ok := (&specialization{bindings: map[string]ast.Expression{}}).substituteFunctionAST(template, "template_u8")
	if !ok {
		t.Fatal("the copy failed")
	}
	if !reflect.DeepEqual(template, reference) {
		t.Errorf("the copy changed the template at %s", firstDifference(reflect.ValueOf(reference), reflect.ValueOf(template), "FunctionStatement"))
	}
	for _, place := range shared(template, instance) {
		t.Errorf("%s", place)
	}
	from, to := reflect.ValueOf(template).Elem(), reflect.ValueOf(instance).Elem()
	for i := 0; i < declaration.NumField(); i++ {
		name := declaration.Field(i).Name
		switch disposition := specializedDeclarationFields[name]; {
		case name == "BaseNode":
			if len(instance.LeadingTrivia()) != 0 || len(instance.TrailingTrivia()) != 0 {
				t.Errorf("the instance has the template's comments")
			}
		case name == "Name":
			if instance.Name == nil || instance.Name.Value != "template_u8" || instance.Name.Token != template.Name.Token {
				t.Errorf("the instance is named %+v, want template_u8 at the template's name", instance.Name)
			}
		case disposition == "carried" || disposition == "rebuilt":
			if !reflect.DeepEqual(from.Field(i).Interface(), to.Field(i).Interface()) {
				t.Errorf("%s is %s, and differs at %s", name, disposition, firstDifference(from.Field(i), to.Field(i), name))
			}
		default:
			if from.Field(i).IsZero() {
				t.Errorf("the populated template has no %s; the test does not exercise it", name)
			}
			if !to.Field(i).IsZero() {
				t.Errorf("the instance has the template's %s, which the table says it does not have: %s", name, disposition)
			}
		}
	}
}

// What made the first report: the statement `_ = keep(n)` keeps its
// discard in the specialization, and the body's value is ().
func TestSpecializationKeepsADiscard(t *testing.T) {
	source := "keep: (n: u32): u32 = n\ndrop[T]: (x: T, n: u32): () { _ = keep(n) }\nmain: (): i32 { drop[u8](u8(1), u32(2)); 0 }\n"
	tc := setupTypeChecker(source)
	tc.CheckProgram(parseSyntaxSpec(t, source))
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the specialization is refused: %v", errors)
	}
	instances := tc.InstantiatedFunctions()
	if len(instances) != 1 {
		t.Fatalf("%d specializations, want one", len(instances))
	}
	body, isBlock := instances[0].Body.(*ast.BlockExpression)
	if !isBlock || len(body.Block.Statements) != 1 {
		t.Fatalf("the body is %s", instances[0].Body)
	}
	if statement, isExpression := body.Block.Statements[0].(*ast.ExpressionStatement); !isExpression || !statement.Discard {
		t.Fatalf("the statement lost its discard: %#v", body.Block.Statements[0])
	}
}

// unspecialized states, for every kind of statement and expression the
// syntax tree has and the copy does not carry, why a generic body does not
// hold it or what the copy says when it does. A kind that is added to the
// syntax tree and is in neither list fails
// TestEveryKindOfSyntaxIsCopiedOrAccountedFor: carry it in the copy, or
// say here why not.
var unspecialized = map[string]string{
	// Expressions.
	"FunctionTypeExpression": "a type, copied where a type stands (ownedType); the parser reads none where an expression stands",
	"ImportExpression":       "an import is a package-level declaration's value",
	"TryExpression":          "lowered to a match before the checker runs (compiler/try.go)",
	// Statements.
	"FunctionStatement":     "refused: a function declared inside a body is a declaration with marks of its own, which the copy does not carry (OAK-T1007)",
	"ReturnStatement":       "lowered by the parser when the body is complete (parser/return.go)",
	"IfStatement":           "made by the lowering after the checker, from a Bool match in statement position",
	"ADTType":               "a type is declared at package level",
	"InterfaceType":         "an interface is declared at package level",
	"InterfaceMethod":       "part of an interface declaration",
	"TagDeclaration":        "a tag is declared at package level",
	"TypeParameter":         "part of a declaration's head",
	"PackageStatement":      "the head of a file",
	"ModuleDeclaration":     "a nested package is declared at package level",
	"ImportStatement":       "an import is a package-level statement",
	"ConcurrentDeclaration": "a declaration at package level",
	"LiteralsDeclaration":   "a declaration at package level",
	"ProtocolDeclaration":   "a declaration at package level",
	"REPLCommand":           "a directive of the interactive session, never part of a function",
}

// syntaxKinds reads the syntax tree's own source for the types that are
// statements, expressions and patterns: each declares the marker method of
// its interface.
func syntaxKinds(t *testing.T) (statements, expressions, patterns map[string]bool) {
	t.Helper()
	packages, err := goparser.ParseDir(gotoken.NewFileSet(), "../ast", nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	statements, expressions, patterns = map[string]bool{}, map[string]bool{}, map[string]bool{}
	for _, pkg := range packages {
		for _, file := range pkg.Files {
			for _, decl := range file.Decls {
				method, isMethod := decl.(*goast.FuncDecl)
				if !isMethod || method.Recv == nil || len(method.Recv.List) != 1 {
					continue
				}
				receiver := method.Recv.List[0].Type
				if star, isPointer := receiver.(*goast.StarExpr); isPointer {
					receiver = star.X
				}
				name, isName := receiver.(*goast.Ident)
				if !isName {
					continue
				}
				switch method.Name.Name {
				case "statementNode":
					statements[name.Name] = true
				case "expressionNode":
					expressions[name.Name] = true
				case "patternNode":
					patterns[name.Name] = true
				}
			}
		}
	}
	if len(statements) == 0 || len(expressions) == 0 || len(patterns) == 0 {
		t.Fatalf("read %d statement, %d expression and %d pattern kinds from ../ast", len(statements), len(expressions), len(patterns))
	}
	return statements, expressions, patterns
}

// What a generic body may hold is a closed list: every kind of statement,
// expression and pattern the syntax tree has is one the copy carries, or
// has a stated reason not to be. A function literal and a quantifier were
// in neither list, and a generic function that held one was refused with a
// message about its type arguments.
func TestEveryKindOfSyntaxIsCopiedOrAccountedFor(t *testing.T) {
	statements, expressions, patterns := syntaxKinds(t)
	listed := func(nodes any) map[string]bool {
		out := map[string]bool{}
		list := reflect.ValueOf(nodes)
		for i := 0; i < list.Len(); i++ {
			out[nodeKind(list.Index(i).Interface())] = true
		}
		return out
	}
	accountedFor := map[string]bool{}
	for what, kinds := range map[string]struct{ all, copied map[string]bool }{
		"statement":  {statements, listed(specializedStatements)},
		"expression": {expressions, listed(specializedExpressions)},
		"pattern":    {patterns, listed(specializedPatterns)},
	} {
		for kind := range kinds.all {
			reason, stated := unspecialized[kind]
			switch {
			case kinds.copied[kind] && stated:
				t.Errorf("the %s %s is copied, and unspecialized says it is not: %s", what, kind, reason)
			case !kinds.copied[kind] && !stated:
				t.Errorf("the %s %s is neither copied by genericfn.go nor accounted for: a generic function that holds one is refused; carry it in the copy and list it in this file, or say in unspecialized why a body does not hold it", what, kind)
			}
			accountedFor[kind] = true
		}
		for kind := range kinds.copied {
			if !kinds.all[kind] {
				t.Errorf("the tests list the %s %s, which the syntax tree does not have", what, kind)
			}
		}
	}
	for kind := range unspecialized {
		if !accountedFor[kind] {
			t.Errorf("unspecialized lists %s, which is no statement, expression or pattern of the syntax tree", kind)
		}
	}
}

// A kind the copy does not carry stops it with a reason a reader can use:
// what the construct is, in the words of the language, at the construct.
func TestSpecializationCopySaysWhatItDoesNotCarry(t *testing.T) {
	inner := &ast.FunctionStatement{Token: token.Token{Line: 3, Column: 3}, Name: &ast.Identifier{Token: token.Token{Line: 3, Column: 3}, Value: "inner"}}
	for _, tt := range []struct {
		name string
		copy func(c *specialization) bool
		at   ast.Node
		want string
	}{
		{"a function declared inside the body", func(c *specialization) bool { _, ok := c.substituteStmt(inner); return ok }, inner,
			"the function inner is declared inside its body"},
		{"a statement of another kind", func(c *specialization) bool { _, ok := c.substituteStmt(&ast.IfStatement{}); return ok }, nil,
			"its body holds a form that a specialization does not carry"},
		{"an expression of another kind", func(c *specialization) bool { _, ok := c.substituteExpr(&ast.ImportExpression{}); return ok }, nil,
			"its body holds a form that a specialization does not carry"},
		{"a function type where an expression stands", func(c *specialization) bool { _, ok := c.substituteExpr(&ast.FunctionTypeExpression{}); return ok }, nil,
			"a function type stands where its body has an expression"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			c := &specialization{bindings: map[string]ast.Expression{"T": &ast.Identifier{Value: "u8"}}}
			if tt.copy(c) {
				t.Fatal("the copy carried it")
			}
			if c.refused == nil || c.refused.what != tt.want && !strings.Contains(c.refused.what, tt.want) {
				t.Fatalf("the copy stopped with %+v, want a reason that says %q", c.refused, tt.want)
			}
			if tt.at != nil && c.refused.at != tt.at {
				t.Errorf("the reason is placed at %v, want the construct", c.refused.at)
			}
			if strings.Contains(c.refused.what, "ast.") || strings.Contains(c.refused.what, "*") {
				t.Errorf("the reason names a type of the compiler: %s", c.refused.what)
			}
		})
	}
}

// A typed function literal lists its parameter names twice, with their
// annotations and without, and the two lists hold the same names. So do
// the copy's, and they are the copy's own.
func TestSpecializedLiteralKeepsItsTwoListsOfNames(t *testing.T) {
	name := &ast.Identifier{Value: "n"}
	literal := &ast.FunctionLiteral{
		Arguments:  []*ast.Identifier{name},
		Parameters: []*ast.FunctionParameter{{Name: name, Type: &ast.Identifier{Value: "T"}}},
		ReturnType: &ast.Identifier{Value: "T"},
		Body:       &ast.BlockStatement{Statements: []ast.Statement{&ast.ExpressionStatement{Expression: &ast.Identifier{Value: "n"}}}},
	}
	c := &specialization{bindings: map[string]ast.Expression{"T": &ast.Identifier{Value: "u8"}}}
	copied, ok := c.substituteExpr(literal)
	if !ok {
		t.Fatalf("the copy stopped: %+v", c.refused)
	}
	clone := copied.(*ast.FunctionLiteral)
	if len(clone.Arguments) != 1 || len(clone.Parameters) != 1 || clone.Arguments[0] != clone.Parameters[0].Name {
		t.Fatalf("the copy's two lists hold different names: %v and %v", clone.Arguments, clone.Parameters)
	}
	if clone.Arguments[0] == name {
		t.Errorf("the copy holds the template's name")
	}
	if got := clone.Parameters[0].Type.String() + " " + clone.ReturnType.String(); got != "u8 u8" {
		t.Errorf("the parameter and the result are %s, want u8 u8", got)
	}
	if len(c.literals) != 1 || c.literals[0] != clone {
		t.Errorf("the copy did not note its literal: %v", c.literals)
	}
	// A name that is a type parameter's would be read as the type.
	for _, shadowing := range []*ast.FunctionLiteral{
		{Arguments: []*ast.Identifier{{Value: "T"}}, Body: &ast.BlockStatement{}},
		{Parameters: []*ast.FunctionParameter{{Name: &ast.Identifier{Value: "T"}, Type: &ast.Identifier{Value: "u8"}}}, Body: &ast.BlockStatement{}},
	} {
		c := &specialization{bindings: map[string]ast.Expression{"T": &ast.Identifier{Value: "u8"}}}
		if _, ok := c.substituteExpr(shadowing); ok || c.refused == nil || !strings.Contains(c.refused.what, "has the name of its type parameter T") {
			t.Errorf("a literal's parameter named T: ok=%v, reason %+v", ok, c.refused)
		}
	}
	quantifier := &ast.QuantifierExpression{Binders: []*ast.FunctionParameter{{Name: &ast.Identifier{Value: "T"}, Type: &ast.Identifier{Value: "u8"}}}}
	c = &specialization{bindings: map[string]ast.Expression{"T": &ast.Identifier{Value: "u8"}}}
	if _, ok := c.substituteExpr(quantifier); ok || c.refused == nil || !strings.Contains(c.refused.what, "the binder T has the name of its type parameter T") {
		t.Errorf("a binder named T: ok=%v, reason %+v", ok, c.refused)
	}
}

// `T.Variant(payload)` and `T.Variant` are a method call and a field
// access to the parser. Where T is a type parameter whose argument is a
// declared sum type with that variant, the copy makes them the variant's
// construction, as the compiler does for a declared type before the
// checker runs (compiler/variants.go); under any other condition it copies
// what is written, for the checker to judge as it judges the same text at
// a declared type.
func TestSpecializedQualifiedVariant(t *testing.T) {
	at := token.Token{Line: 5, Column: 23, Literal: "T"}
	qualified := func() *ast.IndexExpression {
		return &ast.IndexExpression{Token: token.Token{Line: 5, Column: 24, Literal: "."}, Dot: true,
			Left: &ast.Identifier{Token: at, Value: "T"}, Index: &ast.Identifier{Token: token.Token{Line: 5, Column: 25}, Value: "Ok"}}
	}
	call := func() *ast.InvocationExpression {
		return &ast.InvocationExpression{Token: token.Token{Line: 5, Column: 27, Literal: "("}, Function: qualified(), Arguments: []ast.Expression{&ast.Identifier{Value: "v"}}}
	}
	status := func(name, variant string) bool { return name == "Status" && (variant == "Ok" || variant == "Bad") }
	option := func(name, variant string) bool { return name == "Option" && variant == "Ok" }
	one := map[string]ast.Expression{"T": &ast.Identifier{Value: "Status"}}
	applied := map[string]ast.Expression{"T": &ast.IndexExpression{TypeForm: ast.IndexGenericType, Left: &ast.Identifier{Value: "Option"}, Index: &ast.Identifier{Value: "u8"}}}

	// With a payload, and without.
	template := call()
	copied, ok := (&specialization{bindings: one, variants: status}).substituteExpr(template)
	variant, isVariant := copied.(*ast.VariantExpression)
	if !ok || !isVariant {
		t.Fatalf("T.Ok(v) at Status is %T %v, want the variant's construction", copied, copied)
	}
	if variant.TypeName == nil || variant.TypeName.Value != "Status" || variant.TypeName.Token != at {
		t.Errorf("the variant's type is %+v, want Status where T was written", variant.TypeName)
	}
	if variant.Variant == nil || variant.Variant.Value != "Ok" || variant.Variant == template.Function.(*ast.IndexExpression).Index {
		t.Errorf("the variant is %+v, want a copy of Ok", variant.Variant)
	}
	if payload, isName := variant.Payload.(*ast.Identifier); !isName || payload.Value != "v" || payload == template.Arguments[0] {
		t.Errorf("the payload is %+v, want a copy of v", variant.Payload)
	}
	if variant.Token != template.Token {
		t.Errorf("the construction stands at %+v, want the call's place", variant.Token)
	}
	bare, ok := (&specialization{bindings: one, variants: status}).substituteExpr(qualified())
	if variant, isVariant := bare.(*ast.VariantExpression); !ok || !isVariant || variant.TypeName.Value != "Status" || variant.Variant.Value != "Ok" || variant.Payload != nil {
		t.Errorf("T.Ok at Status is %T %v, want the variant without a payload", bare, bare)
	}

	// Not a variant of the argument, no declarations at hand, two
	// arguments: what is written, with the argument's name for T.
	for name, c := range map[string]*specialization{
		"another member":  {bindings: one, variants: func(string, string) bool { return false }},
		"no declarations": {bindings: one},
	} {
		copied, ok := c.substituteExpr(call())
		written, isCall := copied.(*ast.InvocationExpression)
		if !ok || !isCall {
			t.Errorf("%s: T.Ok(v) is %T, want the call as written", name, copied)
			continue
		}
		if head, isAccess := written.Function.(*ast.IndexExpression); !isAccess || !head.Dot || head.Left.(*ast.Identifier).Value != "Status" {
			t.Errorf("%s: the callee is %v, want Status.Ok", name, written.Function)
		}
	}
	twoArguments := call()
	twoArguments.Arguments = append(twoArguments.Arguments, &ast.Identifier{Value: "w"})
	if copied, ok := (&specialization{bindings: one, variants: status}).substituteExpr(twoArguments); !ok {
		t.Errorf("a call with two arguments stopped the copy")
	} else if _, isCall := copied.(*ast.InvocationExpression); !isCall {
		t.Errorf("a call with two arguments is %T: a variant has one payload", copied)
	}

	// An argument written as an application has no one name to qualify
	// a variant by: the copy stops and says what to write.
	c := &specialization{bindings: applied, variants: option}
	if _, ok := c.substituteExpr(call()); ok || c.refused == nil {
		t.Fatalf("T.Ok(v) at Option[u8] was copied")
	}
	if !strings.Contains(c.refused.what, "a variant is qualified by a type written as one name") || !strings.Contains(c.refused.help, ".Ok") || c.refused.note != oneNameNote {
		t.Errorf("the copy stopped with %+v", c.refused)
	}
	if name, isName := c.refused.at.(*ast.Identifier); !isName || name.Token != at {
		t.Errorf("the reason is placed at %v, want the type parameter", c.refused.at)
	}
}

// The tokens of a specialization say the package and the file of the
// template and, after them, the specialization (stampSemanticContext). A
// node that two views of the copy hold is reached twice by the stamp: the
// value of a record literal's field, which the literal has by name and in
// written order, and the name of a typed function literal's parameter. The
// second time, the stamp took the token for one that already named another
// specialization and wrote the specialization alone, so the token lost its
// package: a field of the package's own `pub(opaque)` type, read as the
// value of a record literal's field in a generic function, was refused as
// a read from outside the package (OAK-M0110), and the diagnostic had no
// file.
func TestSpecializationIsStampedOnceWhateverHoldsItsNodes(t *testing.T) {
	const template, instance = "pkg#file.oak", "pkg#file.oak|copy_u8"
	var contexts func(v reflect.Value, path string, visit func(path, context string))
	contexts = func(v reflect.Value, path string, visit func(path, context string)) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if !v.IsNil() {
				contexts(v.Elem(), path, visit)
			}
		case reflect.Struct:
			if v.Type() == tokenType {
				visit(path, v.Interface().(token.Token).SemanticContext)
				return
			}
			for i := 0; i < v.NumField(); i++ {
				if field := v.Type().Field(i); field.IsExported() && !field.Anonymous {
					contexts(v.Field(i), path+"."+field.Name, visit)
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				contexts(v.Index(i), fmt.Sprintf("%s[%d]", path, i), visit)
			}
		case reflect.Map:
			for _, key := range v.MapKeys() {
				contexts(v.MapIndex(key), fmt.Sprintf("%s[%v]", path, key), visit)
			}
		}
	}
	specializedCopies(t, false, map[string]ast.Expression{}, func(kind string, original, reference, copied any, ok bool) {
		if !ok {
			t.Errorf("%s: the copy failed", kind)
			return
		}
		stampSemanticContext(reflect.ValueOf(copied), "copy_u8")
		contexts(reflect.ValueOf(copied), nodeKind(copied), func(path, context string) {
			if context != instance {
				t.Errorf("%s: the token at %s says %q, want %q", kind, path, context, instance)
			}
		})
		contexts(reflect.ValueOf(original), nodeKind(original), func(path, context string) {
			if context != template {
				t.Errorf("%s: the stamp reached the template: the token at %s says %q", kind, path, context)
			}
		})
	})

	// What a token says of its package and file is kept whatever follows
	// it, and a token without either takes the specialization alone, as
	// in a single source.
	for existing, want := range map[string]string{
		"":                       "copy_u8",
		"copy_u8":                "copy_u8",
		"pkg#file.oak":           "pkg#file.oak|copy_u8",
		"pkg#file.oak|copy_u8":   "pkg#file.oak|copy_u8",
		"pkg#file.oak|return:3":  "pkg#file.oak|copy_u8",
		"pkg#file.oak|other_u16": "pkg#file.oak|copy_u8",
		"std":                    "std|copy_u8",
		"#Helper":                "#Helper|copy_u8",
	} {
		name := &ast.Identifier{Token: token.Token{SemanticContext: existing}}
		stampSemanticContext(reflect.ValueOf(name), "copy_u8")
		if name.Token.SemanticContext != want {
			t.Errorf("a token that says %q is stamped %q, want %q", existing, name.Token.SemanticContext, want)
		}
	}
}
