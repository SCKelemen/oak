package compiler

import (
	"fmt"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// APISnapshot parses and checks the package, then projects its public semantic
// surface and observable representations into the deterministic format used by
// packageapi.Enforce. Only declarations marked pub are public
// (docs/spec/83-modules.md section 6); visibility is never inferred from
// spelling (docs/spec/82-package-semver.md section 5).
func (comp Compilation) APISnapshot(version string) Stage[packageapi.Snapshot] {
	return comp.WithCodegenChecks().Check().Then(func(model *SemanticModel) (packageapi.Snapshot, error) {
		if _, err := packageapi.ParseVersion(version); err != nil {
			return packageapi.Snapshot{}, err
		}
		if model.Tree != nil && model.Tree.Modules != nil && len(model.Tree.Modules.NestedModules) != 0 {
			// Fail closed: a nested module's pub surface is part of the
			// module's API but is not yet projected as its own snapshot, so
			// an API claim over this package would be incomplete
			// (docs/spec/82-package-semver.md section 6).
			return packageapi.Snapshot{}, fmt.Errorf("package %s declares nested modules (%s); API snapshots do not yet cover nested modules — move them to directories to publish", comp.options.PackageName, strings.Join(model.Tree.Modules.NestedModules, ", "))
		}
		return buildAPISnapshot(comp.options.PackageName, version, model, comp.options)
	})
}

func buildAPISnapshot(packageName, version string, model *SemanticModel, options Options) (packageapi.Snapshot, error) {
	identity := func(text string) string { return text }
	var fullProgram *ast.Program
	if model != nil && model.Tree != nil {
		fullProgram = model.Tree.Root
	}
	if fullProgram == nil && model != nil {
		fullProgram = model.PublicRoot
	}
	return snapshotDeclarationsWithModel(packageName, version, model.PublicRoot, fullProgram, model.TypeChecker, options, identity)
}

// snapshotDeclarations projects the public declarations of one program as a
// package snapshot. The program is either a root package's source surface
// (names as written) or a nested module's elaborated declarations (internal
// names, docs/spec/83-modules.md section 3.5); spell renders every emitted
// name and type text in the package's own spelling, so both routes yield the
// snapshot a directory package would.
func snapshotDeclarations(packageName, version string, program *ast.Program, checker *typechecker.TypeChecker, options Options, spell func(string) string) (packageapi.Snapshot, error) {
	return snapshotDeclarationsWithModel(packageName, version, program, program, checker, options, spell)
}

func snapshotDeclarationsWithModel(packageName, version string, program *ast.Program, fullProgram *ast.Program, checker *typechecker.TypeChecker, options Options, spell func(string) string) (packageapi.Snapshot, error) {
	// A function declared under a builtin's name is compiled under an
	// internal spelling (compiler/builtin_shadow.go); the snapshot names
	// it as the package does.
	written := spell
	spell = func(text string) string { return ast.SourceSpelling(written(text)) }
	layouts, err := resolvePublicStructLayoutsWithModel(program, fullProgram, checker, options)
	if err != nil {
		return packageapi.Snapshot{}, fmt.Errorf("public ABI projection failed: %w", err)
	}
	effects := newAPIEffectIndex(fullProgram, checker)

	snapshot := packageapi.Snapshot{
		Package: packageName,
		Version: version,
		Exports: make(map[string]packageapi.Export),
	}
	for _, statement := range program.Statements {
		var name, kind, typeIdentity string
		var concreteStruct bool
		switch declaration := statement.(type) {
		case *ast.ADTType:
			if declaration.Name == nil || !declaration.Exported {
				continue
			}
			name = declaration.Name.Value
			if declaration.Opaque {
				// pub(opaque) exports the name only: neither the definition
				// nor the layout is public API, so changing them is a patch
				// (docs/spec/83-modules.md section 6.2).
				kind, typeIdentity, concreteStruct = "opaque type", "opaque", false
				break
			}
			kind, typeIdentity, concreteStruct, err = canonicalADTDeclaration(declaration, checker)
		case *ast.InterfaceType:
			if declaration.Name == nil || !declaration.Exported {
				continue
			}
			name, kind = declaration.Name.Value, "interface"
			typeIdentity, err = canonicalInterfaceDeclaration(declaration)
		case *ast.TagDeclaration:
			if declaration.Name == nil || !declaration.Exported {
				continue
			}
			name, kind = declaration.Name.Value, "tag"
			typeIdentity, err = canonicalTagDeclaration(declaration)
		case *ast.ProtocolDeclaration:
			if declaration.Name == nil || !declaration.Exported {
				continue
			}
			name, kind = declaration.Name.Value, "protocol"
			typeIdentity, err = canonicalProtocolDeclaration(declaration)
		case *ast.LiteralsDeclaration:
			// An exported `literals` declaration is an export of its own
			// kind, as an exported protocol is: what either projects is a
			// function of the declaration, and is not listed beside it
			// (docs/spec/82-package-semver.md section 6).
			if declaration.Name == nil || !declaration.Exported {
				continue
			}
			name, kind = declaration.Name.Value, "literals"
			typeIdentity = canonicalLiteralsDeclaration(declaration)
		default:
			continue
		}
		if err != nil {
			return packageapi.Snapshot{}, fmt.Errorf("public %s %q: %w", kind, name, err)
		}
		abi := ""
		if concreteStruct {
			if layout, ok := layouts[name]; ok {
				abi = canonicalRecordABI(layout.representation, layout.spec)
			} else {
				var ok bool
				abi, ok, err = canonicalGenericStructABI(name, program)
				if err != nil {
					return packageapi.Snapshot{}, err
				}
				if !ok {
					return packageapi.Snapshot{}, fmt.Errorf("struct %q has no resolved public layout", name)
				}
			}
		}
		snapshot.Exports[spell(name)] = packageapi.Export{
			Kind: kind,
			Type: spell(typeIdentity),
			ABI:  spell(abi),
		}
	}

	for _, statement := range program.Statements {
		var name, kind string
		switch declaration := statement.(type) {
		case *ast.FunctionStatement:
			if declaration.Name == nil || !declaration.Exported {
				continue
			}
			if declaration.Theorem {
				typeIdentity, err := canonicalTheoremDeclaration(declaration, checker)
				if err != nil {
					return packageapi.Snapshot{}, fmt.Errorf("public theorem %q: %w", declaration.Name.Value, err)
				}
				snapshot.Exports[spell(declaration.Name.Value)] = packageapi.Export{
					Kind: "theorem",
					Type: spell(typeIdentity),
				}
				continue
			}
			effectsText, forbidsText := effects.summarize(declaration)
			if declaration.Receiver != nil {
				receiver, err := canonicalTypeExpression(declaration.Receiver.Type)
				if err != nil {
					return packageapi.Snapshot{}, fmt.Errorf("public method %q: %w", declaration.Name.Value, err)
				}
				name, kind = receiver+"::"+declaration.Name.Value, "method"
				typeIdentity, err := canonicalFunctionDeclaration(declaration)
				if err != nil {
					return packageapi.Snapshot{}, fmt.Errorf("public method %q: %w", name, err)
				}
				snapshot.Exports[spell(name)] = packageapi.Export{
					Kind:    kind,
					Type:    spell(typeIdentity),
					Effects: effectsText,
					Forbids: forbidsText,
				}
				exportFunctionLaws(snapshot.Exports, name, typeIdentity, declaration, spell)
				continue
			}
			name, kind = declaration.Name.Value, "function"
			// An explicit C ABI export is part of the public surface: its symbol
			// is the function's ABI identity, so renaming or removing it is a
			// major change (docs/spec/92-ffi.md section 2.9).
			abi := ""
			if declaration.ExportSymbol != "" {
				abi = "c-export " + declaration.ExportSymbol
			}
			var typeIdentity string
			scheme, ok := checker.Env().Get(name)
			if !ok || scheme == nil || scheme.Type == nil {
				typeIdentity, err = canonicalFunctionDeclaration(declaration)
				if err != nil {
					return packageapi.Snapshot{}, fmt.Errorf("public function %q: %w", name, err)
				}
			} else {
				typeIdentity = canonicalSchemeWithFunction(scheme, declaration)
			}
			snapshot.Exports[spell(name)] = packageapi.Export{
				Kind:    kind,
				Type:    spell(typeIdentity),
				ABI:     abi,
				Effects: effectsText,
				Forbids: forbidsText,
			}
			exportFunctionLaws(snapshot.Exports, name, typeIdentity, declaration, spell)
		case *ast.VariableDeclaration:
			if declaration.Name == nil || !declaration.Exported {
				continue
			}
			name, kind = declaration.Name.Value, "value"
			scheme, ok := checker.Env().Get(name)
			if !ok || scheme == nil || scheme.Type == nil {
				return packageapi.Snapshot{}, fmt.Errorf("public %s %q has no checked type", kind, name)
			}
			typeIdentity := canonicalSchemeWithSyntax(scheme, declaration.Type)
			if declaration.Measured != nil {
				typeIdentity += fmt.Sprintf(" (measured: %d, %d)", declaration.Measured.Lo, declaration.Measured.Hi)
			}
			snapshot.Exports[spell(name)] = packageapi.Export{
				Kind: kind,
				Type: spell(typeIdentity),
			}
		default:
			continue
		}
	}
	return snapshot, nil
}

func canonicalADTDeclaration(declaration *ast.ADTType, checker *typechecker.TypeChecker) (string, string, bool, error) {
	parameters, err := canonicalTypeParameters(declaration.TypeParams)
	if err != nil {
		return "", "", false, err
	}
	if len(declaration.Variants) == 1 {
		variant := declaration.Variants[0]
		if variant == nil {
			return "", "", false, fmt.Errorf("nil variant")
		}
		if record, ok := variant.Literal.(*ast.RecordLiteral); ok {
			identity, err := canonicalTypeExpression(record)
			if err != nil {
				return "", "", false, err
			}
			identity = "record" + parameters + strings.TrimPrefix(identity, "record")
			isStruct := record.Token.TokenKind == token.STRUCT
			kind := "record"
			if isStruct {
				kind = "struct"
			}
			return kind, identity, isStruct, nil
		}
		if infix, ok := variant.Literal.(*ast.InfixExpression); ok && infix.Operator == "&" {
			if scheme, ok := checker.Env().Get(declaration.Name.Value); ok && scheme.Type != nil {
				return "record", "record" + parameters + strings.TrimPrefix(canonicalCheckedType(scheme.Type), "record"), false, nil
			}
		}
		if typechecker.VariantNamesDeclaration(variant, declaration.Name.Value) && variant.Payload != nil && variant.Literal == nil {
			base, err := canonicalTypeExpression(variant.Payload)
			if err != nil {
				return "", "", false, err
			}
			if declaration.Refinement != nil {
				return "alias", "alias" + parameters + "(" + base + " where " + canonicalNodeText(declaration.Refinement) + ")", false, nil
			}
			return "alias", "alias" + parameters + "(" + base + ")", false, nil
		}
	}
	variants := make([]string, 0, len(declaration.Variants))
	for _, variant := range declaration.Variants {
		if variant == nil || variant.Name == nil {
			return "", "", false, fmt.Errorf("unnamed variant")
		}
		part := variant.Name.Value
		if variant.Payload != nil {
			payload, err := canonicalTypeExpression(variant.Payload)
			if err != nil {
				return "", "", false, err
			}
			part += "(" + payload + ")"
		}
		if variant.Literal != nil {
			part += "=" + strings.ReplaceAll(variant.Literal.String(), " ", "")
		}
		if variant.Result != nil {
			result, err := canonicalTypeExpression(variant.Result)
			if err != nil {
				return "", "", false, err
			}
			part += "=>" + result
		}
		variants = append(variants, part)
	}
	return "sum", "sum" + parameters + "{" + strings.Join(variants, "|") + "}", false, nil
}

func canonicalInterfaceDeclaration(declaration *ast.InterfaceType) (string, error) {
	parameters, err := canonicalTypeParameters(declaration.TypeParams)
	if err != nil {
		return "", err
	}
	methods := make([]string, 0, len(declaration.Methods))
	for _, method := range declaration.Methods {
		if method == nil || method.Name == nil {
			return "", fmt.Errorf("unnamed method")
		}
		parts := make([]string, 0, len(method.Parameters)+1)
		if method.ReceiverType != nil {
			receiver, err := canonicalTypeExpression(method.ReceiverType)
			if err != nil {
				return "", err
			}
			parts = append(parts, receiver)
		}
		for _, parameter := range method.Parameters {
			identity, err := canonicalTypeExpression(parameter.Type)
			if err != nil {
				return "", err
			}
			parts = append(parts, identity)
		}
		result := "()"
		if method.ReturnType != nil {
			result, err = canonicalTypeExpression(method.ReturnType)
			if err != nil {
				return "", err
			}
		}
		methods = append(methods, method.Name.Value+"("+strings.Join(parts, ",")+")->"+result)
	}
	sort.Strings(methods)
	return "interface" + parameters + "{" + strings.Join(methods, ";") + "}", nil
}

func canonicalTagDeclaration(declaration *ast.TagDeclaration) (string, error) {
	if declaration.Opaque {
		return "opaque", nil
	}
	if declaration.Schema == nil {
		return "", fmt.Errorf("missing tag schema")
	}
	schemaIdentity, err := canonicalTypeExpression(declaration.Schema)
	if err != nil {
		return "", err
	}
	return "tag" + strings.TrimPrefix(schemaIdentity, "record"), nil
}

// canonicalLiteralsDeclaration is the identity of an exported `literals`
// declaration: its strings in the order it declares them, which is the
// index `name_which` gives and the order of the tables it projects.
func canonicalLiteralsDeclaration(declaration *ast.LiteralsDeclaration) string {
	parts := make([]string, 0, len(declaration.Literals))
	for _, literal := range declaration.Literals {
		if literal != nil {
			parts = append(parts, strconv.Quote(literal.Value))
		}
	}
	return "literals{" + strings.Join(parts, ",") + "}"
}

func canonicalProtocolDeclaration(declaration *ast.ProtocolDeclaration) (string, error) {
	parts := make([]string, 0, 8)
	if len(declaration.Resources) > 0 {
		resources := make([]string, 0, len(declaration.Resources))
		for _, r := range declaration.Resources {
			if r != nil {
				resources = append(resources, r.Value)
			}
		}
		sort.Strings(resources)
		parts = append(parts, "resources="+strings.Join(resources, ","))
	}
	if declaration.Initial != nil {
		parts = append(parts, "initial="+declaration.Initial.Value)
	}
	if len(declaration.Facts) > 0 {
		facts := make([]string, 0, len(declaration.Facts))
		for _, fact := range declaration.Facts {
			if fact == nil || fact.Name == nil {
				return "", fmt.Errorf("invalid protocol fact")
			}
			markers := make([]string, 0, len(fact.Markers))
			for _, m := range fact.Markers {
				if m != nil {
					markers = append(markers, m.Value)
				}
			}
			facts = append(facts, fact.Name.Value+"="+strings.Join(markers, "|"))
		}
		sort.Strings(facts)
		parts = append(parts, "facts="+strings.Join(facts, ","))
	}
	if declaration.Data != nil {
		dataIdentity, err := canonicalTypeExpression(declaration.Data)
		if err != nil {
			return "", fmt.Errorf("protocol data: %w", err)
		}
		parts = append(parts, "data="+dataIdentity)
	}
	if declaration.Init != nil {
		names := make([]string, 0, len(declaration.Init.Fields))
		for name := range declaration.Init.Fields {
			names = append(names, name)
		}
		sort.Strings(names)
		initFields := make([]string, 0, len(names))
		for _, name := range names {
			initFields = append(initFields, name+":"+canonicalNodeText(declaration.Init.Fields[name]))
		}
		parts = append(parts, "init={"+strings.Join(initFields, ",")+"}")
	}
	if len(declaration.Transitions) > 0 {
		transitions := make([]string, 0, len(declaration.Transitions))
		for _, t := range declaration.Transitions {
			if t == nil || t.Name == nil || t.From == nil || t.To == nil {
				return "", fmt.Errorf("invalid protocol transition")
			}
			var b strings.Builder
			b.WriteString(t.Name.Value)
			if t.Param != nil {
				paramType, err := canonicalTypeExpression(t.Param.Type)
				if err != nil {
					return "", fmt.Errorf("transition %q parameter: %w", t.Name.Value, err)
				}
				paramName := ""
				if t.Param.Name != nil {
					paramName = t.Param.Name.Value + ":"
				}
				b.WriteString("(" + paramName + paramType + ")")
			}
			b.WriteString(":" + t.From.Value + "->" + t.To.Value)
			if t.Guard != nil {
				b.WriteString(" when " + canonicalNodeText(t.Guard))
			}
			if t.Effects != nil {
				b.WriteString(" then " + canonicalNodeText(t.Effects))
			}
			if t.Callable != nil {
				b.WriteString(" via ")
				if t.Trusted {
					b.WriteString("unsafe ")
				}
				if t.CallableType != nil {
					b.WriteString(t.CallableType.Value + ".")
				}
				b.WriteString(t.Callable.Value)
				if len(t.Modes) > 0 {
					modes := make([]string, 0, len(t.Modes))
					for _, m := range t.Modes {
						if m == nil || m.Name == nil {
							continue
						}
						if m.Contract != nil {
							contract := m.Name.Value + "(" + strings.Join(m.Contract.Modes, ",") + ")"
							if m.Contract.ReturnsFresh {
								contract += ":fresh"
							}
							modes = append(modes, contract)
							continue
						}
						modes = append(modes, m.Mode+" "+m.Name.Value)
					}
					b.WriteString("(" + strings.Join(modes, ",") + ")")
				}
				if t.Result != nil {
					b.WriteString(":" + t.Result.Kind)
					if len(t.Result.Names) > 0 {
						resultNames := make([]string, 0, len(t.Result.Names))
						for _, n := range t.Result.Names {
							if n != nil {
								resultNames = append(resultNames, n.Value)
							}
						}
						b.WriteString(" " + strings.Join(resultNames, ","))
					}
				}
			}
			transitions = append(transitions, b.String())
		}
		parts = append(parts, "transitions=["+strings.Join(transitions, ";")+"]")
	}
	if len(declaration.Fairness) > 0 {
		fairness := make([]string, 0, len(declaration.Fairness))
		for _, f := range declaration.Fairness {
			if f == nil || f.Step == nil {
				continue
			}
			kind := "weak"
			if f.Strong {
				kind = "strong"
			}
			fairness = append(fairness, kind+":"+f.Step.Value)
		}
		sort.Strings(fairness)
		parts = append(parts, "fairness=["+strings.Join(fairness, ",")+"]")
	}
	if len(declaration.Liveness) > 0 {
		liveness := make([]string, 0, len(declaration.Liveness))
		for _, l := range declaration.Liveness {
			if l == nil || l.Target == nil {
				continue
			}
			if l.From != nil {
				liveness = append(liveness, canonicalNodeText(l.From)+"->"+canonicalNodeText(l.Target))
			} else {
				liveness = append(liveness, canonicalNodeText(l.Target))
			}
		}
		sort.Strings(liveness)
		parts = append(parts, "liveness=["+strings.Join(liveness, ";")+"]")
	}
	return "protocol{" + strings.Join(parts, ";") + "}", nil
}

func canonicalTheoremDeclaration(declaration *ast.FunctionStatement, checker *typechecker.TypeChecker) (string, error) {
	var checkedFn *typechecker.FunctionType
	if checker != nil && declaration.Name != nil {
		if scheme, ok := checker.Env().Get(declaration.Name.Value); ok && scheme != nil {
			checkedFn, _ = scheme.Type.(*typechecker.FunctionType)
		}
	}
	params := make([]string, 0, len(declaration.Parameters))
	for i, param := range declaration.Parameters {
		if param == nil {
			return "", fmt.Errorf("invalid theorem parameter")
		}
		var typeText string
		if checkedFn != nil && i < len(checkedFn.Parameters) {
			typeText = canonicalCheckedTypeWithSyntax(checkedFn.Parameters[i], param.Type)
		} else {
			var err error
			typeText, err = canonicalTypeExpression(param.Type)
			if err != nil {
				return "", err
			}
		}
		if param.Name != nil {
			params = append(params, param.Name.Value+":"+typeText)
		} else {
			params = append(params, typeText)
		}
	}
	bodyText := canonicalNodeText(declaration.Body)
	if _, isBlock := declaration.Body.(*ast.BlockExpression); !isBlock {
		bodyText = "{ " + bodyText + " }"
	}
	return "theorem(" + strings.Join(params, ",") + ")" + bodyText, nil
}

// exportFunctionLaws records each declared algebraic law (`laws { ... }`,
// docs/spec/10-syntax.md section 14a) on an exported function, operator, or
// method as its own public "law" export so removing or weakening a law is a
// major change, reordering laws is a patch, and adding a new law is minor,
// while leaving the function's own signature intact for sealed imports.
func exportFunctionLaws(exports map[string]packageapi.Export, ownerName, fnTypeIdentity string, declaration *ast.FunctionStatement, spell func(string) string) {
	if declaration == nil || len(declaration.Laws) == 0 {
		return
	}
	ownerPrefix := spell(ownerName)
	subject := fnTypeIdentity
	if declaration.Operator != "" {
		subject = "operator(" + declaration.Operator + ") " + subject
	}
	for _, law := range declaration.Laws {
		if law == nil || law.Name == "" {
			continue
		}
		exports[ownerPrefix+"::law::"+law.Name] = packageapi.Export{
			Kind: "law",
			Type: spell("law(" + canonicalLawClause(law) + "): " + subject),
		}
	}
}

func canonicalLawClause(law *ast.LawClause) string {
	if law == nil {
		return ""
	}
	if law.Argument == nil {
		return law.Name
	}
	return law.Name + "(" + canonicalNodeText(law.Argument) + ")"
}

func canonicalBlockText(block *ast.BlockStatement) string {
	if block == nil {
		return ""
	}
	parts := make([]string, 0, len(block.Statements))
	for _, stmt := range block.Statements {
		if stmt == nil {
			continue
		}
		parts = append(parts, strings.TrimSpace(stmt.String()))
	}
	body := strings.Join(parts, "; ")
	if block.Order != "" {
		return "order " + block.Order + " { " + body + " }"
	}
	return body
}

func canonicalNodeText(node ast.Node) string {
	if node == nil {
		return ""
	}
	switch n := node.(type) {
	case *ast.BlockExpression:
		if n.Block == nil {
			return "{}"
		}
		if n.Block.Order != "" {
			return canonicalBlockText(n.Block)
		}
		return "{ " + canonicalBlockText(n.Block) + " }"
	case *ast.BlockStatement:
		return "{ " + canonicalBlockText(n) + " }"
	default:
		return strings.TrimSpace(node.String())
	}
}

func canonicalEffectNames(effects []*ast.EffectName) []string {
	seen := make(map[string]bool, len(effects))
	names := make([]string, 0, len(effects))
	for _, e := range effects {
		if e == nil {
			continue
		}
		key := effectKey(e)
		if !seen[key] {
			seen[key] = true
			names = append(names, key)
		}
	}
	sort.Strings(names)
	return names
}

func canonicalEffectClause(keyword string, names []string) string {
	return keyword + "{" + strings.Join(names, ",") + "}"
}

type apiEffectIndex struct {
	functions map[string]*ast.FunctionStatement
	globals   *effectBinding
	facts     map[string]*effectFacts
	checker   *typechecker.TypeChecker
}

func newAPIEffectIndex(fullProgram *ast.Program, checker *typechecker.TypeChecker) *apiEffectIndex {
	if fullProgram == nil {
		return nil
	}
	functions, order := effectFunctions(fullProgram)
	globals := globalEffectBindings(fullProgram, checker)
	facts := make(map[string]*effectFacts, len(order))
	for _, name := range order {
		facts[name] = collectEffectFacts(functions[name], functions, globals, checker)
	}
	return &apiEffectIndex{
		functions: functions,
		globals:   globals,
		facts:     facts,
		checker:   checker,
	}
}

func (idx *apiEffectIndex) summarize(fn *ast.FunctionStatement) (effectsText, forbidsText string) {
	if fn == nil {
		return "", ""
	}
	if len(fn.Forbids) > 0 {
		forbidsText = canonicalEffectClause("forbids", canonicalEffectNames(fn.Forbids))
	}
	names := make(map[string]bool)
	for _, e := range fn.Effects {
		if e != nil {
			names[effectKey(e)] = true
		}
	}
	unknown := false
	if idx != nil {
		key := fn.BindingName()
		own := idx.facts[key]
		if own == nil {
			// The checked program holds no function of this name: a generic
			// function, which it holds as its instances. The public surface
			// has the declaration, which no checker typed.
			own = collectDeclaredEffectFacts(fn, idx.functions, idx.globals, idx.checker)
		}
		if own != nil {
			reachable := reachableEffects(key, own, idx.facts)
			for effect := range reachable.effects {
				names[effect] = true
			}
			unknown = reachable.unknownSite != ""
		}
	} else {
		foreign := fn.ExternSymbol != "" || fn.AsmBacked || fn.Body == nil
		if foreign && !fn.EffectsDeclared {
			unknown = true
		}
	}
	sorted := make([]string, 0, len(names)+1)
	for name := range names {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)
	if unknown {
		sorted = append(sorted, "?")
	}
	if len(sorted) > 0 || fn.EffectsDeclared {
		effectsText = canonicalEffectClause("effects", sorted)
	}
	return effectsText, forbidsText
}

func canonicalTypeParameters(parameters []*ast.TypeParameter) (string, error) {
	parts := make([]string, 0, len(parameters))
	for _, parameter := range parameters {
		if parameter == nil || parameter.Name == nil {
			return "", fmt.Errorf("invalid type parameter")
		}
		part := parameter.Name.Value
		if parameter.Constraint != nil {
			constraint, err := canonicalTypeExpression(parameter.Constraint)
			if err != nil {
				return "", err
			}
			part += ":" + constraint
		}
		parts = append(parts, part)
	}
	if len(parts) == 0 {
		return "", nil
	}
	return "[" + strings.Join(parts, ",") + "]", nil
}

func canonicalFunctionDeclaration(function *ast.FunctionStatement) (string, error) {
	typeParameters := make([]string, 0, len(function.TypeParams))
	for _, parameter := range function.TypeParams {
		if parameter == nil || parameter.Name == nil {
			return "", fmt.Errorf("invalid type parameter")
		}
		part := parameter.Name.Value
		if parameter.Constraint != nil {
			constraint, err := canonicalTypeExpression(parameter.Constraint)
			if err != nil {
				return "", err
			}
			part += ":" + constraint
		}
		typeParameters = append(typeParameters, part)
	}
	parameters := make([]string, 0, len(function.Parameters))
	for _, parameter := range function.Parameters {
		if parameter == nil {
			return "", fmt.Errorf("invalid value parameter")
		}
		identity, err := canonicalTypeExpression(parameter.Type)
		if err != nil {
			return "", err
		}
		if parameter.Variadic {
			identity = "..." + identity
		}
		parameters = append(parameters, identity)
	}
	result := "()"
	if function.ReturnType != nil {
		var err error
		result, err = canonicalTypeExpression(function.ReturnType)
		if err != nil {
			return "", err
		}
		if retFn, isRetFn := function.ReturnType.(*ast.FunctionTypeExpression); isRetFn && retFn.EffectsDeclared {
			result = "(" + result + ")"
		}
	}
	prefix := ""
	if len(typeParameters) != 0 {
		prefix = "forall[" + strings.Join(typeParameters, ",") + "]."
	}
	if function.Receiver != nil {
		receiver, err := canonicalTypeExpression(function.Receiver.Type)
		if err != nil {
			return "", err
		}
		prefix += "receiver[" + receiver + "]."
	}
	return prefix + "fn(" + strings.Join(parameters, ",") + ")->" + result, nil
}

func canonicalTypeExpression(expression ast.Expression) (string, error) {
	switch value := expression.(type) {
	case *ast.RecordLiteral:
		names := make([]string, 0, len(value.Fields))
		for name := range value.Fields {
			names = append(names, name)
		}
		sort.Strings(names)
		fields := make([]string, 0, len(names))
		for _, name := range names {
			fieldType, err := canonicalTypeExpression(value.Fields[name])
			if err != nil {
				return "", err
			}
			fields = append(fields, name+":"+fieldType)
		}
		row := ""
		if value.Extension != nil {
			row = "|" + value.Extension.Value
		}
		return "record{" + strings.Join(fields, ",") + row + "}", nil
	case *ast.FunctionTypeExpression:
		parameters := make([]string, 0, len(value.Parameters))
		for _, parameter := range value.Parameters {
			identity, err := canonicalTypeExpression(parameter)
			if err != nil {
				return "", err
			}
			parameters = append(parameters, identity)
		}
		result := "()"
		if value.Return != nil {
			var err error
			result, err = canonicalTypeExpression(value.Return)
			if err != nil {
				return "", err
			}
			if retFn, isRetFn := value.Return.(*ast.FunctionTypeExpression); isRetFn && (retFn.EffectsDeclared || value.EffectsDeclared) {
				result = "(" + result + ")"
			}
		}
		row := ""
		if value.EffectsDeclared {
			row = " " + canonicalEffectClause("effects", canonicalEffectNames(value.Effects))
		}
		return "fn(" + strings.Join(parameters, ",") + ")->" + result + row, nil
	case *ast.IndexExpression:
		if value == nil {
			return "", fmt.Errorf("nil indexed type")
		}
		base, err := canonicalTypeExpression(value.Left)
		if err != nil {
			return "", err
		}
		if value.TypeForm == ast.IndexArrayType {
			return canonicalArrayType(base, value.Index)
		}
		if value.TypeForm == ast.IndexGenericType {
			if intLit, ok := value.Index.(*ast.IntegerLiteral); ok {
				return appendGenericArgumentCanonical(base, typechecker.ValueArgumentAtom(intLit)), nil
			}
			arg, err := canonicalTypeExpression(value.Index)
			if err != nil {
				return "", err
			}
			return appendGenericArgumentCanonical(base, arg), nil
		}
		switch index := value.Index.(type) {
		case *ast.Identifier:
			if index.Value == "" {
				return "[]" + base, nil
			}
			if index.Value == "*" {
				return "[*]" + base, nil
			}
			return appendGenericArgumentCanonical(base, canonicalTypeText(index.Value)), nil
		case *ast.IntegerLiteral:
			return "[" + strconv.FormatInt(index.Value, 10) + "]" + base, nil
		default:
			arg, err := canonicalTypeExpression(value.Index)
			if err != nil {
				return "", err
			}
			return appendGenericArgumentCanonical(base, arg), nil
		}
	case *ast.InfixExpression:
		if value.Operator == "&" || value.Operator == "|" {
			left, err := canonicalTypeExpression(value.Left)
			if err != nil {
				return "", err
			}
			right, err := canonicalTypeExpression(value.Right)
			if err != nil {
				return "", err
			}
			parts := []string{left, right}
			sort.Strings(parts)
			return strings.Join(parts, value.Operator), nil
		}
	}
	identity, err := semanticTypeName(expression)
	if err != nil {
		return "", err
	}
	return canonicalTypeText(identity), nil
}

// canonicalArrayType spells an array type as the bracketed length and the
// canonical element type. The length is a const expression, not a type
// argument (docs/spec/20-types.md section 11.0).
func canonicalArrayType(base string, index ast.Expression) (string, error) {
	if identifier, ok := index.(*ast.Identifier); ok {
		if identifier == nil {
			return "", fmt.Errorf("nil array length")
		}
		if identifier.Value == "" {
			return "[]" + base, nil
		}
		if identifier.Value == "*" {
			return "[*]" + base, nil
		}
	}
	length, err := arrayLengthName(index)
	if err != nil {
		return "", err
	}
	return "[" + canonicalTypeText(length) + "]" + base, nil
}

func appendGenericArgumentCanonical(base, argument string) string {
	if strings.HasSuffix(base, "]") {
		depth := 0
		for i := len(base) - 1; i >= 0; i-- {
			switch base[i] {
			case ']':
				depth++
			case '[':
				depth--
				if depth == 0 {
					return base[:len(base)-1] + "," + argument + "]"
				}
			}
		}
	}
	return base + "[" + argument + "]"
}

func canonicalDefinitionType(typ semir.Type) string {
	parameters := make([]string, 0, len(typ.Parameters))
	for _, parameter := range typ.Parameters {
		constraint := canonicalIntersection(parameter.Constraint)
		if constraint == "" {
			parameters = append(parameters, parameter.Name)
		} else {
			parameters = append(parameters, parameter.Name+":"+constraint)
		}
	}
	prefix := string(typ.Kind)
	if len(parameters) != 0 {
		prefix += "[" + strings.Join(parameters, ",") + "]"
	}
	switch typ.Kind {
	case semir.TypeRecord:
		fields := append([]semir.Field(nil), typ.Fields...)
		sort.Slice(fields, func(i, j int) bool { return fields[i].Name < fields[j].Name })
		parts := make([]string, 0, len(fields))
		for _, field := range fields {
			parts = append(parts, field.Name+":"+canonicalTypeText(field.Type))
		}
		return prefix + "{" + strings.Join(parts, ",") + "}"
	case semir.TypeAlias:
		return prefix + "(" + canonicalTypeText(typ.Base) + ")"
	case semir.TypeSum:
		variants := make([]string, 0, len(typ.Variants))
		for _, variant := range typ.Variants {
			part := variant.Name
			if variant.Payload != "" {
				part += "(" + canonicalTypeText(variant.Payload) + ")"
			}
			if variant.Result != "" {
				part += "=>" + canonicalTypeText(variant.Result)
			}
			variants = append(variants, part)
		}
		return prefix + "{" + strings.Join(variants, "|") + "}"
	case semir.TypeInterface:
		methods := append([]semir.Method(nil), typ.Methods...)
		sort.Slice(methods, func(i, j int) bool { return methods[i].Name < methods[j].Name })
		parts := make([]string, 0, len(methods))
		for _, method := range methods {
			params := make([]string, 0, len(method.Parameters))
			for _, parameter := range method.Parameters {
				params = append(params, canonicalTypeText(parameter.Type))
			}
			parts = append(parts, method.Name+"("+strings.Join(params, ",")+")->"+canonicalTypeText(method.Return))
		}
		return prefix + "{" + strings.Join(parts, ";") + "}"
	default:
		return prefix
	}
}

func canonicalSchemePrefix(scheme *typechecker.TypeScheme) string {
	vars := append([]string(nil), scheme.TypeVars...)
	constraints := make([]string, 0, len(scheme.Constraints))
	for _, constraint := range scheme.Constraints {
		interfaces := append([]string(nil), constraint.Interfaces...)
		sort.Strings(interfaces)
		constraints = append(constraints, constraint.Var+":"+strings.Join(interfaces, "&"))
	}
	sort.Strings(constraints)
	prefix := ""
	if len(vars) != 0 {
		prefix = "forall[" + strings.Join(vars, ",") + "]."
	}
	if len(constraints) != 0 {
		prefix += "where[" + strings.Join(constraints, ",") + "]."
	}
	return prefix
}

func canonicalScheme(scheme *typechecker.TypeScheme) string {
	return canonicalSchemePrefix(scheme) + canonicalCheckedType(scheme.Type)
}

func canonicalSchemeWithFunction(scheme *typechecker.TypeScheme, fn *ast.FunctionStatement) string {
	if fn == nil {
		return canonicalScheme(scheme)
	}
	fnType, isFn := scheme.Type.(*typechecker.FunctionType)
	if !isFn {
		return canonicalScheme(scheme)
	}
	params := make([]string, 0, len(fnType.Parameters))
	for i, parameter := range fnType.Parameters {
		var paramSyntax ast.Expression
		if i < len(fn.Parameters) && fn.Parameters[i] != nil {
			paramSyntax = fn.Parameters[i].Type
		}
		params = append(params, canonicalCheckedTypeWithSyntax(parameter, paramSyntax))
	}
	if fnType.Variadic && len(params) != 0 {
		params[len(params)-1] = "..." + strings.TrimPrefix(params[len(params)-1], "[]")
	}
	result := canonicalCheckedTypeWithSyntax(fnType.ReturnType, fn.ReturnType)
	if retFn, isRetFn := fn.ReturnType.(*ast.FunctionTypeExpression); isRetFn && retFn.EffectsDeclared {
		result = "(" + result + ")"
	}
	return canonicalSchemePrefix(scheme) + "fn(" + strings.Join(params, ",") + ")->" + result
}

func canonicalSchemeWithSyntax(scheme *typechecker.TypeScheme, syntax ast.Expression) string {
	if syntax == nil {
		return canonicalScheme(scheme)
	}
	return canonicalSchemePrefix(scheme) + canonicalCheckedTypeWithSyntax(scheme.Type, syntax)
}

func canonicalCheckedTypeWithSyntax(typ typechecker.Type, syntax ast.Expression) string {
	if syntax == nil {
		return canonicalCheckedType(typ)
	}
	switch value := typ.(type) {
	case *typechecker.FunctionType:
		fnSyntax, ok := syntax.(*ast.FunctionTypeExpression)
		if !ok {
			return canonicalCheckedType(typ)
		}
		params := make([]string, 0, len(value.Parameters))
		for i, parameter := range value.Parameters {
			var paramSyntax ast.Expression
			if i < len(fnSyntax.Parameters) {
				paramSyntax = fnSyntax.Parameters[i]
			}
			params = append(params, canonicalCheckedTypeWithSyntax(parameter, paramSyntax))
		}
		if value.Variadic && len(params) != 0 {
			params[len(params)-1] = "..." + strings.TrimPrefix(params[len(params)-1], "[]")
		}
		result := canonicalCheckedTypeWithSyntax(value.ReturnType, fnSyntax.Return)
		if retFn, isRetFn := fnSyntax.Return.(*ast.FunctionTypeExpression); isRetFn && (retFn.EffectsDeclared || fnSyntax.EffectsDeclared) {
			result = "(" + result + ")"
		}
		row := ""
		if fnSyntax.EffectsDeclared {
			row = " " + canonicalEffectClause("effects", canonicalEffectNames(fnSyntax.Effects))
		}
		return "fn(" + strings.Join(params, ",") + ")->" + result + row
	case *typechecker.ArrayType:
		idxSyntax, ok := syntax.(*ast.IndexExpression)
		if !ok {
			return canonicalCheckedType(typ)
		}
		prefix := "[" + strconv.FormatInt(value.Length, 10) + "]"
		if value.IsSpan {
			prefix = "[*]"
		} else if value.IsSlice {
			prefix = "[]"
		}
		return prefix + canonicalCheckedTypeWithSyntax(value.ElementType, idxSyntax.Left)
	case *typechecker.GenericType:
		idxSyntax, ok := syntax.(*ast.IndexExpression)
		if !ok {
			return canonicalCheckedType(typ)
		}
		_, syntaxArgs, flatOK := flattenGenericApplication(idxSyntax)
		if !flatOK || len(syntaxArgs) != len(value.TypeArgs) {
			return canonicalCheckedType(typ)
		}
		args := make([]string, 0, len(value.TypeArgs))
		for i, arg := range value.TypeArgs {
			args = append(args, canonicalCheckedTypeWithSyntax(arg, syntaxArgs[i]))
		}
		return modules.DemangleText(value.Name) + "[" + strings.Join(args, ",") + "]"
	case *typechecker.RecordType:
		if value.Name != "" {
			return modules.DemangleText(value.Name)
		}
		recSyntax, ok := syntax.(*ast.RecordLiteral)
		if !ok {
			return canonicalCheckedType(typ)
		}
		names := make([]string, 0, len(value.Fields))
		for name := range value.Fields {
			names = append(names, name)
		}
		sort.Strings(names)
		fields := make([]string, 0, len(names))
		for _, name := range names {
			fields = append(fields, name+":"+canonicalCheckedTypeWithSyntax(value.Fields[name], recSyntax.Fields[name]))
		}
		row := ""
		if value.Open {
			row = "|" + value.Row
		}
		return "record{" + strings.Join(fields, ",") + row + "}"
	default:
		return canonicalCheckedType(typ)
	}
}

func canonicalCheckedType(typ typechecker.Type) string {
	switch value := typ.(type) {
	case *typechecker.PrimitiveType:
		if value.Refinement != "" {
			return modules.DemangleText(value.Refinement)
		}
		return canonicalTypeText(value.Name)
	case *typechecker.StringType:
		return value.String()
	case *typechecker.BoolType:
		return "Bool"
	case *typechecker.UnitType:
		return "()"
	case *typechecker.NeverType:
		return "never"
	case *typechecker.AnyType:
		return "any"
	case *typechecker.ADTType:
		return modules.DemangleText(value.Name)
	case *typechecker.NarrowedADTVariantType:
		args := make([]string, 0, len(value.TypeArgs))
		for _, arg := range value.TypeArgs {
			args = append(args, canonicalCheckedType(arg))
		}
		application := modules.DemangleText(value.ADTName)
		if len(args) != 0 {
			application += "[" + strings.Join(args, ",") + "]"
		}
		return application + "::" + value.VariantName
	case *typechecker.RecordType:
		// A declared record or struct is part of the API by name; its shape
		// is the named export's own definition (and for pub(opaque) types, no
		// part of the API at all). Spelling it structurally here would leak
		// opaque representations through every signature mentioning them.
		if value.Name != "" {
			return modules.DemangleText(value.Name)
		}
		names := make([]string, 0, len(value.Fields))
		for name := range value.Fields {
			names = append(names, name)
		}
		sort.Strings(names)
		fields := make([]string, 0, len(names))
		for _, name := range names {
			fields = append(fields, name+":"+canonicalCheckedType(value.Fields[name]))
		}
		row := ""
		if value.Open {
			row = "|" + value.Row
		}
		return "record{" + strings.Join(fields, ",") + row + "}"
	case *typechecker.InterfaceType:
		return modules.DemangleText(value.Name)
	case *typechecker.UnionType:
		return canonicalTypeSet("|", value.Types)
	case *typechecker.IntersectionType:
		return canonicalTypeSet("&", value.Types)
	case *typechecker.FieldAccessorType:
		return "." + value.Field
	case *typechecker.FunctionType:
		params := make([]string, 0, len(value.Parameters))
		for _, parameter := range value.Parameters {
			params = append(params, canonicalCheckedType(parameter))
		}
		if value.Variadic && len(params) != 0 {
			params[len(params)-1] = "..." + strings.TrimPrefix(params[len(params)-1], "[]")
		}
		return "fn(" + strings.Join(params, ",") + ")->" + canonicalCheckedType(value.ReturnType)
	case *typechecker.ArrayType:
		prefix := "[" + strconv.FormatInt(value.Length, 10) + "]"
		if value.IsSpan {
			prefix = "[*]"
		} else if value.IsSlice {
			prefix = "[]"
		}
		return prefix + canonicalCheckedType(value.ElementType)
	case *typechecker.GenericType:
		args := make([]string, 0, len(value.TypeArgs))
		for _, arg := range value.TypeArgs {
			args = append(args, canonicalCheckedType(arg))
		}
		return modules.DemangleText(value.Name) + "[" + strings.Join(args, ",") + "]"
	case *typechecker.TypeVar:
		if value.Name != "" {
			return value.Name
		}
		return "#" + strconv.Itoa(value.ID)
	case *typechecker.ConstIntType:
		// The number the program wrote (docs/spec/20-types.md section 11.0).
		return value.String()
	case *typechecker.AtomicType:
		return "Atomic[" + canonicalCheckedType(value.Element) + "]"
	case *typechecker.CType, *typechecker.SimdType, *typechecker.MmioRegisterType:
		return value.String()
	default:
		return typ.String()
	}
}

func canonicalTypeSet(separator string, types []typechecker.Type) string {
	parts := make([]string, 0, len(types))
	for _, typ := range types {
		parts = append(parts, canonicalCheckedType(typ))
	}
	sort.Strings(parts)
	return strings.Join(parts, separator)
}

func canonicalIntersection(text string) string {
	if text == "" {
		return ""
	}
	parts := strings.Split(text, " & ")
	for i := range parts {
		parts[i] = strings.TrimSpace(parts[i])
	}
	sort.Strings(parts)
	return strings.Join(parts, "&")
}

func canonicalTypeText(text string) string {
	var out strings.Builder
	identifier := make([]rune, 0)
	flush := func() {
		if len(identifier) == 0 {
			return
		}
		word := string(identifier)
		switch word {
		case "byte":
			word = "u8"
		case "rune":
			word = "u32"
		}
		out.WriteString(word)
		identifier = identifier[:0]
	}
	for _, r := range text {
		if unicode.IsLetter(r) || unicode.IsDigit(r) || r == '_' {
			identifier = append(identifier, r)
			continue
		}
		flush()
		if !unicode.IsSpace(r) {
			out.WriteRune(r)
		}
	}
	flush()
	return out.String()
}

type resolvedRecordLayout struct {
	representation semir.Representation
	spec           semir.RecordLayoutSpec
}

func resolvePublicStructLayouts(program *ast.Program, options Options) (map[string]resolvedRecordLayout, error) {
	return resolvePublicStructLayoutsWithModel(program, program, nil, options)
}

func resolvePublicStructLayoutsWithModel(program *ast.Program, fullProgram *ast.Program, checker *typechecker.TypeChecker, options Options) (map[string]resolvedRecordLayout, error) {
	resolver := newAPILayoutResolver(program, fullProgram, checker, options)
	type candidate struct {
		name     string
		required bool
	}
	candidates := make([]candidate, 0)
	for _, statement := range program.Statements {
		declaration, ok := statement.(*ast.ADTType)
		if !ok || declaration.Name == nil || len(declaration.TypeParams) != 0 || len(declaration.Variants) != 1 {
			continue
		}
		record, ok := declaration.Variants[0].Literal.(*ast.RecordLiteral)
		if ok && record.Token.TokenKind == token.STRUCT {
			// Only exported, non-opaque structs expose a public ABI layout;
			// private and pub(opaque) structs are resolved on a best-effort
			// basis in case a public struct embeds one, without blocking the
			// snapshot when they hold non-ABI field types.
			candidates = append(candidates, candidate{
				name:     declaration.Name.Value,
				required: declaration.Exported && !declaration.Opaque,
			})
		}
	}
	resolved := make(map[string]resolvedRecordLayout, len(candidates))
	var unresolved []string
	for _, c := range candidates {
		layout, ok, err := resolver.placeNamed(c.name)
		if err != nil {
			if c.required {
				return nil, fmt.Errorf("struct %q: %w", c.name, err)
			}
			continue
		}
		if !ok {
			if c.required {
				unresolved = append(unresolved, c.name)
			}
			continue
		}
		resolved[c.name] = layout
	}
	if len(unresolved) > 0 {
		sort.Strings(unresolved)
		return nil, fmt.Errorf("cannot resolve layouts for %s", strings.Join(unresolved, ", "))
	}
	return resolved, nil
}

type apiLayoutResolver struct {
	options     Options
	checker     *typechecker.TypeChecker
	records     map[string]*ast.RecordLiteral
	unions      map[string]*ast.ADTType
	refinements map[string]ast.Expression
	aliases     map[string]ast.Expression
	templates   map[string]*ast.ADTType
	resolved    map[string]resolvedRecordLayout
	placing     map[string]bool
}

func newAPILayoutResolver(program, fullProgram *ast.Program, checker *typechecker.TypeChecker, options Options) *apiLayoutResolver {
	r := &apiLayoutResolver{
		options:     options,
		checker:     checker,
		records:     make(map[string]*ast.RecordLiteral),
		unions:      make(map[string]*ast.ADTType),
		refinements: make(map[string]ast.Expression),
		aliases:     make(map[string]ast.Expression),
		templates:   make(map[string]*ast.ADTType),
		resolved:    make(map[string]resolvedRecordLayout),
		placing:     make(map[string]bool),
	}
	register := func(declaration *ast.ADTType, overwrite bool) {
		if declaration == nil || declaration.Name == nil {
			return
		}
		name := declaration.Name.Value
		if len(declaration.TypeParams) > 0 {
			if overwrite || r.templates[name] == nil {
				r.templates[name] = declaration
			}
			return
		}
		if !overwrite {
			if _, exists := r.records[name]; exists {
				return
			}
			if _, exists := r.unions[name]; exists {
				return
			}
			if _, exists := r.refinements[name]; exists {
				return
			}
			if _, exists := r.aliases[name]; exists {
				return
			}
		}
		if declaration.Refinement != nil {
			if len(declaration.Variants) == 1 && declaration.Variants[0] != nil && declaration.Variants[0].Payload != nil {
				r.refinements[name] = declaration.Variants[0].Payload
			}
			return
		}
		if literal, isRecord := recordShape(declaration); isRecord {
			r.records[name] = literal
			return
		}
		if len(declaration.Variants) == 1 && declaration.Variants[0] != nil &&
			typechecker.VariantNamesDeclaration(declaration.Variants[0], name) &&
			declaration.Variants[0].Payload != nil && declaration.Variants[0].Literal == nil {
			r.aliases[name] = declaration.Variants[0].Payload
			return
		}
		r.unions[name] = declaration
	}
	// Register the elaborated program first so cross-package types, stdlib
	// templates (Option, Result), and elaborated field references win over
	// unelaborated alias syntax in PublicRoot.
	if fullProgram != nil {
		for _, statement := range fullProgram.Statements {
			if declaration, ok := statement.(*ast.ADTType); ok {
				register(declaration, true)
			}
		}
	}
	if program != nil && program != fullProgram {
		for _, statement := range program.Statements {
			if declaration, ok := statement.(*ast.ADTType); ok {
				register(declaration, false)
			}
		}
	}
	if checker != nil {
		for _, specialized := range specializedInstantiationDeclarations(checker, r.templates) {
			register(specialized, false)
		}
	}
	return r
}

func (r *apiLayoutResolver) ptrBytes() uint32 {
	if r.options.PtrSize == 32 {
		return 4
	}
	return 8
}

func (r *apiLayoutResolver) fatPointerLayout(firstField string) (semir.Representation, bool, error) {
	ptr := r.ptrBytes()
	layout, err := semir.NaturalRecordLayout([]semir.RecordFieldRepresentation{
		{Name: firstField, Size: ptr, Alignment: ptr},
		{Name: "len", Size: 4, Alignment: 4},
	})
	if err != nil {
		return semir.Representation{}, false, err
	}
	return layout, true, nil
}

func (r *apiLayoutResolver) placeNamed(name string) (resolvedRecordLayout, bool, error) {
	if cached, ok := r.resolved[name]; ok {
		return cached, true, nil
	}
	if r.placing[name] {
		return resolvedRecordLayout{}, false, fmt.Errorf("%s contains itself by value", name)
	}
	r.placing[name] = true
	defer delete(r.placing, name)

	if record, ok := r.records[name]; ok {
		layout, spec, placed, err := r.placeRecordLiteral(record)
		if err != nil || !placed {
			return resolvedRecordLayout{}, placed, err
		}
		res := resolvedRecordLayout{representation: layout, spec: spec}
		r.resolved[name] = res
		return res, true, nil
	}
	if union, ok := r.unions[name]; ok {
		layout, placed, err := r.placeUnion(union)
		if err != nil || !placed {
			return resolvedRecordLayout{}, placed, err
		}
		res := resolvedRecordLayout{representation: layout}
		r.resolved[name] = res
		return res, true, nil
	}
	if base, ok := r.refinements[name]; ok {
		rep, placed, err := r.typeRepresentation(name, base)
		if err != nil || !placed {
			return resolvedRecordLayout{}, placed, err
		}
		res := resolvedRecordLayout{representation: semir.Representation{Resolved: true, Size: rep.Size, Alignment: rep.Alignment}}
		r.resolved[name] = res
		return res, true, nil
	}
	if target, ok := r.aliases[name]; ok {
		rep, placed, err := r.typeRepresentation(name, target)
		if err != nil || !placed {
			return resolvedRecordLayout{}, placed, err
		}
		res := resolvedRecordLayout{representation: semir.Representation{Resolved: true, Size: rep.Size, Alignment: rep.Alignment}}
		r.resolved[name] = res
		return res, true, nil
	}
	return resolvedRecordLayout{}, false, nil
}

func (r *apiLayoutResolver) placeRecordLiteral(record *ast.RecordLiteral) (semir.Representation, semir.RecordLayoutSpec, bool, error) {
	if record == nil || record.Extension != nil {
		return semir.Representation{}, semir.RecordLayoutSpec{}, false, nil
	}
	fields := make([]semir.RecordFieldRepresentation, 0, len(record.FieldOrder))
	spec := semir.RecordLayoutSpec{}
	if record.Layout != nil {
		spec.Packed = record.Layout.Packed
		spec.Align = record.Layout.Align
		spec.NoPadding = record.Layout.NoPadding
	}
	for _, field := range record.FieldOrder {
		representation, ok, err := r.typeRepresentation(field.Name, field.Value)
		if err != nil {
			return semir.Representation{}, semir.RecordLayoutSpec{}, false, err
		}
		if !ok {
			return semir.Representation{}, semir.RecordLayoutSpec{}, false, nil
		}
		if spec.Packed {
			if _, isAtomic := atomicCarrierOf(field.Value); isAtomic {
				return semir.Representation{}, semir.RecordLayoutSpec{}, false, fmt.Errorf("packed struct cannot hold atomic field %q", field.Name)
			}
			if field.Align != 0 {
				return semir.Representation{}, semir.RecordLayoutSpec{}, false, fmt.Errorf("packed struct cannot raise field %q alignment", field.Name)
			}
		}
		if field.Align != 0 {
			if field.Align < representation.Alignment {
				return semir.Representation{}, semir.RecordLayoutSpec{}, false, fmt.Errorf("field %q alignment %d is below natural alignment %d", field.Name, field.Align, representation.Alignment)
			}
			representation.Alignment = field.Align
		}
		fields = append(fields, representation)
	}
	layout, err := semir.RecordLayoutWithSpec(fields, spec)
	return layout, spec, err == nil, err
}

func (r *apiLayoutResolver) placeUnion(union *ast.ADTType) (semir.Representation, bool, error) {
	if union == nil {
		return semir.Representation{}, false, nil
	}
	payloads := make([]semir.RecordFieldRepresentation, 0, len(union.Variants))
	for _, variant := range union.Variants {
		if variant == nil || variant.Name == nil || variant.Payload == nil || unitPayload(variant.Payload) {
			continue
		}
		rep, ok, err := r.typeRepresentation(variant.Name.Value, variant.Payload)
		if err != nil || !ok {
			return semir.Representation{}, ok, err
		}
		payloads = append(payloads, rep)
	}
	layout, err := semir.TaggedUnionLayout(payloads)
	return layout, err == nil, err
}

func (r *apiLayoutResolver) typeRepresentation(name string, expression ast.Expression) (semir.RecordFieldRepresentation, bool, error) {
	if expression == nil {
		return semir.RecordFieldRepresentation{}, false, nil
	}
	// Foreign function pointer c.Fn[...] lowers to void*.
	if _, isCFn := typechecker.CFnTypeExpression(expression); isCFn {
		ptr := r.ptrBytes()
		return semir.RecordFieldRepresentation{Name: name, Size: ptr, Alignment: ptr}, true, nil
	}
	// Oak function type (A) -> B lowers to a plain function pointer.
	if _, isFn := expression.(*ast.FunctionTypeExpression); isFn {
		ptr := r.ptrBytes()
		return semir.RecordFieldRepresentation{Name: name, Size: ptr, Alignment: ptr}, true, nil
	}
	// Inline closed semantic record type { a: u8, b: u32 }.
	if inlineRecord, isRecord := expression.(*ast.RecordLiteral); isRecord {
		if len(inlineRecord.FieldOrder) == 0 || inlineRecord.Extension != nil {
			return semir.RecordFieldRepresentation{}, false, nil
		}
		layout, _, ok, err := r.placeRecordLiteral(inlineRecord)
		if err != nil || !ok {
			return semir.RecordFieldRepresentation{}, ok, err
		}
		return semir.RecordFieldRepresentation{Name: name, Size: layout.Size, Alignment: layout.Alignment}, true, nil
	}
	if indexed, ok := expression.(*ast.IndexExpression); ok {
		if base, isIdent := indexed.Left.(*ast.Identifier); isIdent && base.Value == "Atomic" {
			return r.typeRepresentation(name, indexed.Index)
		}
		// Views []T, spans [*]T, and Buffer[T] / Buffer[T, S] share the {base, len} struct.
		marker, isMarker := indexed.Index.(*ast.Identifier)
		if isBufferType(indexed) || (isMarker && (marker.Value == "" || marker.Value == "*")) {
			layout, placed, err := r.fatPointerLayout("base")
			if err != nil || !placed {
				return semir.RecordFieldRepresentation{}, placed, err
			}
			return semir.RecordFieldRepresentation{Name: name, Size: layout.Size, Alignment: layout.Alignment}, true, nil
		}
		// Generic refinement application (e.g. Bounded[8]).
		if r.checker != nil {
			if refName, isRef := r.checker.RefinementApplicationName(indexed); isRef {
				return r.typeRepresentation(name, &ast.Identifier{Token: indexed.Token, Value: refName})
			}
			if mangled, isADT := r.checker.ADTApplicationName(indexed); isADT {
				if layout, placed, err := r.placeNamed(mangled); err != nil {
					return semir.RecordFieldRepresentation{}, false, err
				} else if placed {
					return semir.RecordFieldRepresentation{Name: name, Size: layout.representation.Size, Alignment: layout.representation.Alignment}, true, nil
				}
			}
		}
		// Generic struct / sum / alias / refinement instantiation fallback.
		if layout, placed, err := r.placeGenericApplication(indexed); err != nil {
			return semir.RecordFieldRepresentation{}, false, err
		} else if placed {
			return semir.RecordFieldRepresentation{Name: name, Size: layout.Size, Alignment: layout.Alignment}, true, nil
		}
		// Fixed-length owned array [N]T.
		if indexed.TypeForm != ast.IndexGenericType {
			if length, fixed := indexed.Index.(*ast.IntegerLiteral); fixed && !length.Wide && length.Value > 0 && uint64(length.Value) <= uint64(^uint32(0)) {
				element, ok, err := r.typeRepresentation(name, indexed.Left)
				if err != nil || !ok {
					return semir.RecordFieldRepresentation{}, ok, err
				}
				total := uint64(element.Size) * uint64(length.Value)
				if total > uint64(^uint32(0)) {
					return semir.RecordFieldRepresentation{}, false, nil
				}
				return semir.RecordFieldRepresentation{Name: name, Size: uint32(total), Alignment: element.Alignment}, true, nil
			}
		}
		return semir.RecordFieldRepresentation{}, false, nil
	}
	identifier, ok := expression.(*ast.Identifier)
	if !ok {
		return semir.RecordFieldRepresentation{}, false, nil
	}
	if rep, exists := semir.FieldRepresentations[identifier.Value]; exists {
		rep.Name = name
		return rep, true, nil
	}
	if nested, placed, err := r.placeNamed(identifier.Value); err != nil || placed {
		if err != nil {
			return semir.RecordFieldRepresentation{}, false, err
		}
		return semir.RecordFieldRepresentation{Name: name, Size: nested.representation.Size, Alignment: nested.representation.Alignment}, true, nil
	}
	if r.checker != nil {
		if baseName, _, isRef := r.checker.Refinement(identifier.Value); isRef {
			return r.typeRepresentation(name, &ast.Identifier{Token: identifier.Token, Value: baseName})
		}
	}
	return semir.RecordFieldRepresentation{}, false, nil
}

func (r *apiLayoutResolver) placeGenericApplication(application *ast.IndexExpression) (semir.Representation, bool, error) {
	name, arguments, ok := flattenGenericApplication(application)
	if !ok {
		return semir.Representation{}, false, nil
	}
	template, exists := r.templates[name]
	if !exists || len(template.TypeParams) != len(arguments) {
		return semir.Representation{}, false, nil
	}
	key, err := canonicalTypeExpression(application)
	if err != nil {
		return semir.Representation{}, false, err
	}
	if cached, ok := r.resolved[key]; ok {
		return cached.representation, true, nil
	}
	if r.placing[key] {
		return semir.Representation{}, false, fmt.Errorf("%s contains itself by value", key)
	}
	r.placing[key] = true
	defer delete(r.placing, key)

	bindings := make(map[string]ast.Expression, len(arguments))
	for i, parameter := range template.TypeParams {
		if parameter == nil || parameter.Name == nil {
			return semir.Representation{}, false, fmt.Errorf("generic type %q has invalid type parameters", name)
		}
		bindings[parameter.Name.Value] = arguments[i]
	}

	if template.Refinement != nil && len(template.Variants) == 1 && template.Variants[0] != nil && template.Variants[0].Payload != nil {
		baseExpr := template.Variants[0].Payload
		if substituted, ok := typechecker.SubstituteTypeAST(baseExpr, bindings); ok {
			baseExpr = substituted
		}
		rep, placed, err := r.typeRepresentation(name, baseExpr)
		if err != nil || !placed {
			return semir.Representation{}, placed, err
		}
		layout := semir.Representation{Resolved: true, Size: rep.Size, Alignment: rep.Alignment}
		r.resolved[key] = resolvedRecordLayout{representation: layout}
		return layout, true, nil
	}

	if record, isRecord := recordShape(template); isRecord {
		instantiated := *record
		instantiated.Fields = make(map[string]ast.Expression, len(record.Fields))
		instantiated.FieldOrder = make([]ast.RecordField, 0, len(record.FieldOrder))
		for _, field := range record.FieldOrder {
			fieldType, ok := typechecker.SubstituteTypeAST(field.Value, bindings)
			if !ok {
				return semir.Representation{}, false, fmt.Errorf("generic struct %q field %q cannot be specialized", name, field.Name)
			}
			copyField := field
			copyField.Value = fieldType
			instantiated.Fields[field.Name] = fieldType
			instantiated.FieldOrder = append(instantiated.FieldOrder, copyField)
		}
		layout, spec, placed, err := r.placeRecordLiteral(&instantiated)
		if err != nil || !placed {
			return semir.Representation{}, placed, err
		}
		r.resolved[key] = resolvedRecordLayout{representation: layout, spec: spec}
		return layout, true, nil
	}

	if len(template.Variants) == 1 && template.Variants[0] != nil &&
		typechecker.VariantNamesDeclaration(template.Variants[0], name) &&
		template.Variants[0].Payload != nil && template.Variants[0].Literal == nil {
		target, ok := typechecker.SubstituteTypeAST(template.Variants[0].Payload, bindings)
		if !ok {
			return semir.Representation{}, false, fmt.Errorf("generic alias %q cannot be specialized", name)
		}
		rep, placed, err := r.typeRepresentation(name, target)
		if err != nil || !placed {
			return semir.Representation{}, placed, err
		}
		layout := semir.Representation{Resolved: true, Size: rep.Size, Alignment: rep.Alignment}
		r.resolved[key] = resolvedRecordLayout{representation: layout}
		return layout, true, nil
	}

	// Generic tagged union (e.g. Option[u32], Result[u64, u8]).
	payloads := make([]semir.RecordFieldRepresentation, 0, len(template.Variants))
	for _, variant := range template.Variants {
		if variant == nil || variant.Name == nil || variant.Payload == nil || unitPayload(variant.Payload) {
			continue
		}
		// The payload takes the arguments in the order the variant's
		// result names the parameters, as in the declaration of the
		// instance that the backends lay out
		// (docs/spec/90-backend.md section 5c).
		payloadBindings := bindings
		if moved, isMoved := r.checker.MovedPayloadArgumentSyntax(name, variant.Name.Value, arguments); isMoved {
			payloadBindings = make(map[string]ast.Expression, len(moved))
			for i, parameter := range template.TypeParams {
				payloadBindings[parameter.Name.Value] = moved[i]
			}
		}
		payloadType, ok := typechecker.SubstituteTypeAST(variant.Payload, payloadBindings)
		if !ok {
			return semir.Representation{}, false, fmt.Errorf("generic union %q variant %q cannot be specialized", name, variant.Name.Value)
		}
		rep, placed, err := r.typeRepresentation(variant.Name.Value, payloadType)
		if err != nil || !placed {
			return semir.Representation{}, placed, err
		}
		payloads = append(payloads, rep)
	}
	layout, err := semir.TaggedUnionLayout(payloads)
	if err != nil {
		return semir.Representation{}, false, err
	}
	r.resolved[key] = resolvedRecordLayout{representation: layout}
	return layout, true, nil
}

func resolveRecordLayout(record *ast.RecordLiteral, resolved map[string]resolvedRecordLayout, options Options, program *ast.Program) (semir.Representation, semir.RecordLayoutSpec, bool, error) {
	fields := make([]semir.RecordFieldRepresentation, 0, len(record.FieldOrder))
	for _, field := range record.FieldOrder {
		representation, ok, err := fieldRepresentation(field, resolved, options, program)
		if err != nil {
			return semir.Representation{}, semir.RecordLayoutSpec{}, false, err
		}
		if !ok {
			return semir.Representation{}, semir.RecordLayoutSpec{}, false, nil
		}
		fields = append(fields, representation)
	}
	spec := semir.RecordLayoutSpec{}
	if record.Layout != nil {
		spec.Packed = record.Layout.Packed
		spec.Align = record.Layout.Align
		spec.NoPadding = record.Layout.NoPadding
	}
	layout, err := semir.RecordLayoutWithSpec(fields, spec)
	return layout, spec, err == nil, err
}

func fieldRepresentation(field ast.RecordField, resolved map[string]resolvedRecordLayout, options Options, program *ast.Program) (semir.RecordFieldRepresentation, bool, error) {
	representation, ok, err := naturalTypeRepresentation(field.Name, field.Value, resolved, options, program)
	if err != nil {
		return semir.RecordFieldRepresentation{}, false, err
	}
	if !ok {
		return semir.RecordFieldRepresentation{}, false, nil
	}
	if field.Align != 0 {
		if field.Align < representation.Alignment {
			return semir.RecordFieldRepresentation{}, false, fmt.Errorf("field %q alignment %d is below natural alignment %d", field.Name, field.Align, representation.Alignment)
		}
		representation.Alignment = field.Align
	}
	return representation, true, nil
}

func naturalTypeRepresentation(name string, expression ast.Expression, resolved map[string]resolvedRecordLayout, options Options, program *ast.Program) (semir.RecordFieldRepresentation, bool, error) {
	if indexed, ok := expression.(*ast.IndexExpression); ok {
		if base, isIdent := indexed.Left.(*ast.Identifier); isIdent && base.Value == "Atomic" {
			return naturalTypeRepresentation(name, indexed.Index, resolved, options, program)
		}
		if layout, ok, err := resolveGenericStructApplication(indexed, resolved, options, program); err != nil {
			return semir.RecordFieldRepresentation{}, false, err
		} else if ok {
			return semir.RecordFieldRepresentation{Name: name, Size: layout.Size, Alignment: layout.Alignment}, true, nil
		}
		if length, fixed := indexed.Index.(*ast.IntegerLiteral); fixed && length.Value >= 0 {
			element, ok, err := naturalTypeRepresentation(name, indexed.Left, resolved, options, program)
			if err != nil {
				return semir.RecordFieldRepresentation{}, false, err
			}
			if !ok {
				return semir.RecordFieldRepresentation{}, false, nil
			}
			total := uint64(element.Size) * uint64(length.Value)
			if total > uint64(^uint32(0)) {
				return semir.RecordFieldRepresentation{}, false, nil
			}
			return semir.RecordFieldRepresentation{Name: name, Size: uint32(total), Alignment: element.Alignment}, true, nil
		}
	}
	identifier, ok := expression.(*ast.Identifier)
	if !ok {
		return semir.RecordFieldRepresentation{}, false, nil
	}
	fixed := map[string]semir.RecordFieldRepresentation{
		"u8": {Size: 1, Alignment: 1}, "i8": {Size: 1, Alignment: 1}, "byte": {Size: 1, Alignment: 1},
		"f8e4m3": {Size: 1, Alignment: 1}, "f8e5m2": {Size: 1, Alignment: 1},
		"u16": {Size: 2, Alignment: 2}, "i16": {Size: 2, Alignment: 2},
		"f16": {Size: 2, Alignment: 2}, "bf16": {Size: 2, Alignment: 2},
		"u32": {Size: 4, Alignment: 4}, "i32": {Size: 4, Alignment: 4}, "rune": {Size: 4, Alignment: 4}, "Bool": {Size: 4, Alignment: 4},
		"f32": {Size: 4, Alignment: 4},
		"u64": {Size: 8, Alignment: 8}, "i64": {Size: 8, Alignment: 8},
		"f64":  {Size: 8, Alignment: 8},
		"u128": {Size: 16, Alignment: 16},
	}
	if options.IntSize == 32 {
		fixed["int"], fixed["uint"] = fixed["i32"], fixed["u32"]
	} else {
		fixed["int"], fixed["uint"] = fixed["i64"], fixed["u64"]
	}
	if options.PtrSize == 32 {
		fixed["ptr"], fixed["uptr"] = fixed["u32"], fixed["u32"]
	} else {
		fixed["ptr"], fixed["uptr"] = fixed["u64"], fixed["u64"]
	}
	if representation, exists := fixed[identifier.Value]; exists {
		representation.Name = name
		return representation, true, nil
	}
	if nested, exists := resolved[identifier.Value]; exists {
		return semir.RecordFieldRepresentation{Name: name, Size: nested.representation.Size, Alignment: nested.representation.Alignment}, true, nil
	}
	return semir.RecordFieldRepresentation{}, false, nil
}

func resolveGenericStructApplication(application *ast.IndexExpression, resolved map[string]resolvedRecordLayout, options Options, program *ast.Program) (semir.Representation, bool, error) {
	name, arguments, ok := flattenGenericApplication(application)
	if !ok {
		return semir.Representation{}, false, nil
	}
	key, err := canonicalTypeExpression(application)
	if err != nil {
		return semir.Representation{}, false, err
	}
	if cached, ok := resolved[key]; ok {
		return cached.representation, true, nil
	}
	for _, statement := range program.Statements {
		template, ok := statement.(*ast.ADTType)
		if !ok || template.Name == nil || template.Name.Value != name || len(template.TypeParams) != len(arguments) || len(template.Variants) != 1 {
			continue
		}
		record, ok := template.Variants[0].Literal.(*ast.RecordLiteral)
		if !ok || record.Token.TokenKind != token.STRUCT {
			return semir.Representation{}, false, nil
		}
		bindings := make(map[string]ast.Expression, len(arguments))
		for i, parameter := range template.TypeParams {
			if parameter == nil || parameter.Name == nil {
				return semir.Representation{}, false, fmt.Errorf("generic struct %q has invalid type parameters", name)
			}
			bindings[parameter.Name.Value] = arguments[i]
		}
		instantiated := *record
		instantiated.Fields = make(map[string]ast.Expression, len(record.Fields))
		instantiated.FieldOrder = make([]ast.RecordField, 0, len(record.FieldOrder))
		for _, field := range record.FieldOrder {
			fieldType, ok := typechecker.SubstituteTypeAST(field.Value, bindings)
			if !ok {
				return semir.Representation{}, false, fmt.Errorf("generic struct %q field %q cannot be specialized", name, field.Name)
			}
			copyField := field
			copyField.Value = fieldType
			instantiated.Fields[field.Name] = fieldType
			instantiated.FieldOrder = append(instantiated.FieldOrder, copyField)
		}
		layout, spec, ok, err := resolveRecordLayout(&instantiated, resolved, options, program)
		if err != nil || !ok {
			return semir.Representation{}, ok, err
		}
		resolved[key] = resolvedRecordLayout{representation: layout, spec: spec}
		return layout, true, nil
	}
	return semir.Representation{}, false, nil
}

func flattenGenericApplication(expression ast.Expression) (string, []ast.Expression, bool) {
	switch value := expression.(type) {
	case *ast.Identifier:
		if value == nil || value.Value == "" {
			return "", nil, false
		}
		return value.Value, nil, true
	case *ast.IndexExpression:
		name, arguments, ok := flattenGenericApplication(value.Left)
		if !ok || value.Index == nil {
			return "", nil, false
		}
		return name, append(arguments, value.Index), true
	default:
		return "", nil, false
	}
}

func canonicalRecordABI(representation semir.Representation, spec semir.RecordLayoutSpec) string {
	parts := []string{
		"size=" + strconv.FormatUint(uint64(representation.Size), 10),
		"align=" + strconv.FormatUint(uint64(representation.Alignment), 10),
		"packed=" + strconv.FormatBool(spec.Packed),
		"declared-align=" + strconv.FormatUint(uint64(spec.Align), 10),
	}
	for _, field := range representation.Fields {
		parts = append(parts, field.Name+"@"+strconv.FormatUint(uint64(field.Offset), 10)+":"+strconv.FormatUint(uint64(field.Size), 10))
	}
	return strings.Join(parts, ";")
}

func canonicalGenericStructABI(name string, program *ast.Program) (string, bool, error) {
	for _, statement := range program.Statements {
		declaration, ok := statement.(*ast.ADTType)
		if !ok || declaration.Name == nil || declaration.Name.Value != name || len(declaration.TypeParams) == 0 || len(declaration.Variants) != 1 {
			continue
		}
		record, ok := declaration.Variants[0].Literal.(*ast.RecordLiteral)
		if !ok || record.Token.TokenKind != token.STRUCT {
			continue
		}
		spec := semir.RecordLayoutSpec{}
		if record.Layout != nil {
			spec.Packed = record.Layout.Packed
			spec.Align = record.Layout.Align
		}
		parts := []string{
			"generic=true",
			"packed=" + strconv.FormatBool(spec.Packed),
			"declared-align=" + strconv.FormatUint(uint64(spec.Align), 10),
		}
		for _, field := range record.FieldOrder {
			identity, err := canonicalTypeExpression(field.Value)
			if err != nil {
				return "", false, fmt.Errorf("struct %q field %q: %w", name, field.Name, err)
			}
			parts = append(parts, field.Name+":"+identity+":align="+strconv.FormatUint(uint64(field.Align), 10))
		}
		return strings.Join(parts, ";"), true, nil
	}
	return "", false, nil
}
