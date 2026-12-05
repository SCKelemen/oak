package compiler

import (
	"fmt"
	"strconv"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/typechecker"
	"github.com/SCKelemen/oak/wasm"
)

// wasmDeclarations classifies a checked module's top-level declarations for
// the core/wasm32 profile (docs/spec/91-wasm.md section 2.1) and returns the
// OptIR profile its functions are lowered under.
//
// Type, record and tag declarations are compile-time declarations with no
// code; a type the profile cannot represent refuses where a signature or an
// expression needs it. A top-level binding is static storage initialized
// before any code runs (docs/spec/60-effects-allocation.md section 10a). The
// module admits only compile-time initialization, so it admits a binding when that
// storage needs no code: a binding whose initializer would run at load
// (OAK-T0501, which the C backend also rejects) or that is placed in a linker
// section refuses the whole module. Among admitted bindings, only one that no
// statement writes and whose constant initializer folds is read as its value
// (docs/spec/90-backend.md section 8a); every other read refuses where it
// occurs.
func wasmDeclarations(model *SemanticModel) (optIRProfile, []*ast.FunctionStatement, error) {
	root, tc := model.Tree.Root, model.TypeChecker
	profile := optIRProfile{constants: map[string]optIRConstant{}, tables: map[string][]optIRConstant{}, globals: map[string]string{}, statements: true, integers: true, aggregates: true, declared: map[string]bool{}}
	targetConstants := map[string]bool{}
	for _, constant := range tc.TargetConstants() {
		targetConstants[constant.Name] = true
	}
	var mutated map[string]bool
	profile.linearStorage = needsLinearStorage(model)
	profile.utf8Validator = utf8Validator(model.Tree.Modules)
	if profile.linearStorage {
		mutated = codegen.VariableGlobalValues(root)
	} else {
		mutated = codegen.MutatedGlobals(root)
	}
	var functions []*ast.FunctionStatement
	// Globals with constant initializers so far, in declaration order: the
	// checker's own judgment (typechecker.checkGlobalInitializer) reads only
	// earlier constants.
	earlier := map[string]bool{}
	for _, statement := range root.Statements {
		switch declaration := statement.(type) {
		case *ast.FunctionStatement:
			functions = append(functions, declaration)
			if declaration.Name != nil {
				profile.declared[declaration.Name.Value] = true
			}
		case *ast.PackageStatement:
			if len(declaration.TypeParams) != 0 {
				return optIRProfile{}, nil, fmt.Errorf("wasm: requires an instantiated package")
			}
		case *ast.ADTType, *ast.TagDeclaration:
			// No code: uses of the declared type are checked where they occur.
		case *ast.VariableDeclaration:
			if err := classifyWasmGlobal(declaration, targetConstants, earlier); err != nil {
				return optIRProfile{}, nil, err
			}
			name := declaration.Name.Value
			if folded, ok := wasmZeroGlobal(declaration, tc, mutated, targetConstants); ok {
				profile.constants[name] = folded
			} else {
				profile.globals[name] = wasmGlobalReason(declaration, tc, mutated, targetConstants)
			}
		default:
			return optIRProfile{}, nil, fmt.Errorf("wasm: top-level %T is outside %s (functions, type/record/tag declarations and global bindings only)", statement, wasm.Profile)
		}
	}
	// constantGlobals is the native backend's fold under the C backend's
	// rule: a typed scalar binding that no statement assigns, index-assigns,
	// borrows or addresses, with a constant initializer, evaluated by the
	// interpreter at the checked widths. A measured constant is the load's
	// value, not the program's (docs/spec/60-effects-allocation.md section
	// 10b), and a target constant is a foreign header's: neither folds here.
	eligible := codegen.ConstantScalarGlobals(root)
	scalarNames := make(map[string]bool, len(eligible))
	for name := range eligible {
		scalarNames[name] = !tc.IsMeasured(name) && !targetConstants[name]
	}
	visitFoldedGlobals(root, tc, func(decl *ast.VariableDeclaration, value object.Object) {
		name := decl.Name.Value
		if tc.IsMeasured(name) || targetConstants[name] || !earlier[name] {
			return
		}
		if constant, ok := foldedScalarGlobal(eligible, decl, value); ok {
			if folded, ok := wasmFoldedConstant(tc, constant); ok {
				profile.constants[name] = folded
				delete(profile.globals, name)
			}
			return
		}
		if mutated[name] || !typechecker.IsConstantInitializerIn(decl.Value, scalarNames) {
			return
		}
		if table := wasmConstantTable(tc, decl, value, profile.linearStorage); table != nil {
			profile.tables[name] = table
			delete(profile.globals, name)
		}
	})
	return profile, functions, nil
}

// wasmConstantTable accepts the same bounded owned arrays as the SSA
// profile. Every element must have its declared scalar representation.
func wasmConstantTable(tc *typechecker.TypeChecker, decl *ast.VariableDeclaration, value object.Object, linear bool) []optIRConstant {
	array, ok := tc.Env().CheckedDeclarationType(decl).(*typechecker.ArrayType)
	elements, evaluated := value.(*object.Array)
	if !ok || !evaluated || array.IsSlice || array.IsSpan || array.Length < 1 || (array.Length > optIRMaxLeaves && !linear) || array.Length > 262144 || int64(len(elements.Elements)) != array.Length {
		return nil
	}
	typ, scalar := checkedOptIRType(tc, array.ElementType)
	if !scalar {
		return nil
	}
	table := make([]optIRConstant, len(elements.Elements))
	for i, element := range elements.Elements {
		c, ok := scalarConstantValue(string(typ), element)
		if !ok {
			return nil
		}
		table[i], ok = wasmFoldedConstant(tc, c)
		if !ok || table[i].typ != typ {
			return nil
		}
	}
	return table
}

// wasmZeroGlobal folds a scalar binding declared without an initializer that
// no statement writes: static storage is zero-initialized when the type
// admits it (docs/spec/60-effects-allocation.md section 10a), so every read
// sees zero, or false for Bool.
func wasmZeroGlobal(declaration *ast.VariableDeclaration, tc *typechecker.TypeChecker, mutated, targetConstants map[string]bool) (optIRConstant, bool) {
	name := declaration.Name.Value
	typeName, named := declaration.Type.(*ast.Identifier)
	if declaration.Value != nil || !named || mutated[name] || declaration.Measured != nil || targetConstants[name] {
		return optIRConstant{}, false
	}
	if typeName.Value == "Bool" {
		return optIRConstant{typ: optir.TypeBool, spelling: "false"}, true
	}
	canonical := tc.FixedWidthName(typeName.Value)
	if width, ok := optIRIntegerType(optir.Type(canonical)); !ok || width > 64 {
		return optIRConstant{}, false
	}
	return optIRConstant{typ: optir.Type(canonical), spelling: "0"}, true
}

// wasmGlobalReason is the refusal for reading an admitted binding that does
// not fold to a constant.
func wasmGlobalReason(declaration *ast.VariableDeclaration, tc *typechecker.TypeChecker, mutated, targetConstants map[string]bool) string {
	name := declaration.Name.Value
	switch {
	case declaration.Measured != nil:
		return fmt.Sprintf("measured constant %s is supplied at load (docs/spec/60-effects-allocation.md section 10b); %s has no measurement hook", name, wasm.Profile)
	case targetConstants[name]:
		return fmt.Sprintf("target constant %s is defined by a foreign header, outside %s", name, wasm.Profile)
	case mutated[name]:
		return fmt.Sprintf("global %s is written, borrowed or addressed by the program; %s has no global or memory section for mutable static storage", name, wasm.Profile)
	}
	if typeName, named := declaration.Type.(*ast.Identifier); named && (typeName.Value == "Bool" || tc.FixedWidthName(typeName.Value) != "") {
		return fmt.Sprintf("global %s does not fold to a constant of its declared type, outside %s", name, wasm.Profile)
	}
	return fmt.Sprintf("global %s is static storage that needs linear memory, outside %s", name, wasm.Profile)
}

func classifyWasmGlobal(declaration *ast.VariableDeclaration, targetConstants, earlier map[string]bool) error {
	if declaration.Name == nil {
		return fmt.Errorf("wasm: unnamed top-level binding is outside %s", wasm.Profile)
	}
	name := declaration.Name.Value
	// A refusal names the binding as the program wrote it: a value the
	// root declares under a builtin type's name stands under an internal
	// spelling (ast.SourceSpelling).
	written := ast.SourceSpelling(name)
	switch {
	case declaration.Section != "":
		return fmt.Errorf("wasm: global %s is placed in section %q; %s has no linker sections", written, declaration.Section, wasm.Profile)
	case declaration.Threadgroup:
		return fmt.Errorf("wasm: global %s is kernel threadgroup storage, outside %s", written, wasm.Profile)
	case declaration.Value == nil, declaration.Measured != nil, targetConstants[name]:
		// Zero-initialized, measured or foreign-header storage needs no code
		// in the module; a read of it refuses where it occurs.
		return nil
	case !typechecker.IsConstantInitializerIn(declaration.Value, earlier):
		return fmt.Errorf("wasm: global %s needs load-time initialization (OAK-T0501); %s runs no code before an export is called", written, wasm.Profile)
	}
	earlier[name] = true
	return nil
}

// wasmFoldedConstant renders one folded global in OptIR's canonical constant
// spelling. A value outside its declared type's range does not fold, so its
// reads refuse instead of carrying a wrapped value.
func wasmFoldedConstant(tc *typechecker.TypeChecker, constant asm.Constant) (optIRConstant, bool) {
	if constant.Type == "Bool" {
		if constant.Value > 1 {
			return optIRConstant{}, false
		}
		return optIRConstant{typ: optir.TypeBool, spelling: strconv.FormatBool(constant.Value == 1)}, true
	}
	canonical := tc.FixedWidthName(constant.Type)
	width, isInteger := optIRIntegerType(optir.Type(canonical))
	if !isInteger || width > 64 {
		return optIRConstant{}, false
	}
	if canonical[0] == 'i' {
		value := int64(constant.Value)
		if width < 64 && (value < -(int64(1)<<(width-1)) || value >= int64(1)<<(width-1)) {
			return optIRConstant{}, false
		}
		return optIRConstant{typ: optir.Type(canonical), spelling: strconv.FormatInt(value, 10)}, true
	}
	if width < 64 && constant.Value >= uint64(1)<<width {
		return optIRConstant{}, false
	}
	return optIRConstant{typ: optir.Type(canonical), spelling: strconv.FormatUint(constant.Value, 10)}, true
}
