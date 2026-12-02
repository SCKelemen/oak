package census

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/asm"
)

// The validator's path executor (asm/verify.go, pathExecutor.run) takes an
// instruction in one of five places, tried in this order. A stage is the
// place a form is taken in; whether the form is modeled is whether the
// functions of that place name its mnemonic.
const (
	// StageSystem: an ordered event of the system-effect model
	// (asm/system_effects.go).
	StageSystem = "system"
	// StageControl: a case of the executor's own switch: a return, a
	// trap, a call, a branch, a table's address.
	StageControl = "control"
	// StageMemory: an instruction whose last operand is a memory operand:
	// the frame, a span, a global, a cell.
	StageMemory = "memory"
	// StageVector: an instruction with a vector register among its
	// operands: stepVector, which tries stepFloat first.
	StageVector = "vector"
	// StageInteger: everything else: step, which ends in stepISA.
	StageInteger = "integer"
)

// Stages are the stages in the order the executor tries them.
var Stages = []string{StageSystem, StageControl, StageMemory, StageVector, StageInteger}

// A root is a function of package asm that takes an instruction at a
// stage, named as the validator declares it, a method with its receiver's
// type. Mnemonic says which of its parameters is a mnemonic, for a
// predicate that is given one and not the instruction.
type root struct {
	Name     string
	Mnemonic []int
}

// stageRoots says where each stage's mnemonics are read from. What a root
// calls with the instruction, or with its mnemonic, is read too
// (harvester.collect), except at the control stage, which is the cases of
// the executor's own switch and nothing they call. The routing between
// the stages is Validator.Stage, written after pathExecutor.run by hand;
// the sets are the code's.
var stageRoots = map[string][]root{
	StageControl: {{Name: "pathExecutor.run"}},
	StageMemory: {
		{Name: "isLoad", Mnemonic: []int{0}}, {Name: "isStoreMnemonic", Mnemonic: []int{0}}, {Name: "isExclusiveStore", Mnemonic: []int{0}},
		{Name: "registerFrameMemory"}, {Name: "pathExecutor.atomicInstruction"},
		{Name: "pathExecutor.frameAccess"}, {Name: "pathExecutor.registerFrameAccess"},
		{Name: "pathExecutor.loadPair"}, {Name: "pathExecutor.load"}, {Name: "pathExecutor.loadVector"},
		{Name: "pathExecutor.globalStore"}, {Name: "pathExecutor.spanStore"},
	},
	StageVector:  {{Name: "pathExecutor.stepVector"}},
	StageInteger: {{Name: "step"}, {Name: "pathExecutor.bindGlobalAddress"}},
}

// Two variables of package asm are read by their keys: the mnemonics of
// the system-effect model, and the condition codes the executor reads
// flags through (a select or a branch on any other code is refused).
const (
	systemEffects = "systemEffectMnemonics"
	conditions    = "verifiableConditions"
)

// A Validator is what the validator's sources say of mnemonics: for each
// stage, the mnemonics its functions name; and the condition codes it
// reads.
type Validator struct {
	stages     map[string]map[string]bool
	conditions map[string]bool
}

// ReadValidator reads the Go sources of package asm in dir and collects
// the mnemonics each stage names. It fails when a root is not declared
// there any more: the validator moved, and stageRoots has to follow.
func ReadValidator(dir string) (*Validator, error) {
	h := &harvester{functions: map[string]*ast.FuncDecl{}, literals: map[string]*ast.CompositeLit{}}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	files := token.NewFileSet()
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(files, filepath.Join(dir, name), nil, parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		if file.Name.Name != "asm" {
			return nil, fmt.Errorf("%s is of package %s: the census reads package asm", filepath.Join(dir, name), file.Name.Name)
		}
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				h.functions[functionKey(d)] = d
			case *ast.GenDecl:
				for _, spec := range d.Specs {
					value, isValue := spec.(*ast.ValueSpec)
					if !isValue {
						continue
					}
					for i, name := range value.Names {
						if i < len(value.Values) {
							if literal, isLiteral := value.Values[i].(*ast.CompositeLit); isLiteral {
								h.literals[name.Name] = literal
							}
						}
					}
				}
			}
		}
	}
	v := &Validator{stages: map[string]map[string]bool{}, conditions: map[string]bool{}}
	for _, stage := range Stages {
		v.stages[stage] = map[string]bool{}
	}
	codes, declared := h.literals[conditions]
	if !declared || len(stringKeys(codes)) == 0 {
		return nil, fmt.Errorf("package asm declares no %s: the conditions the executor reads moved", conditions)
	}
	for _, key := range stringKeys(codes) {
		v.conditions[key] = true
	}
	system, declared := h.literals[systemEffects]
	if !declared {
		return nil, fmt.Errorf("package asm declares no %s: the system-effect model moved", systemEffects)
	}
	for _, key := range stringKeys(system) {
		v.stages[StageSystem][key] = true
	}
	for stage, roots := range stageRoots {
		for _, root := range roots {
			decl, declared := h.functions[root.Name]
			if !declared {
				return nil, fmt.Errorf("package asm declares no %s, which the census reads for the stage %s: the validator moved", root.Name, stage)
			}
			// The executor's own switch is the control stage; what it
			// hands an instruction on to belongs to the other stages.
			h.collect(decl, root.Mnemonic, stage != StageControl, v.stages[stage], map[string]bool{})
		}
	}
	for _, stage := range Stages {
		if len(v.stages[stage]) == 0 {
			return nil, fmt.Errorf("the validator's sources name no mnemonic at the stage %s: the census no longer reads them", stage)
		}
	}
	return v, nil
}

// Mnemonics are the mnemonics a stage names, sorted.
func (v *Validator) Mnemonics(stage string) []string {
	var names []string
	for name := range v.stages[stage] {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// Stage is where the path executor takes the instruction: the order of
// pathExecutor.run. A system effect and a case of the executor's switch go
// by mnemonic, before the operands are looked at.
func (v *Validator) Stage(instruction asm.Instruction) string {
	switch {
	case v.stages[StageSystem][instruction.Mnemonic]:
		return StageSystem
	case v.stages[StageControl][instruction.Mnemonic]:
		return StageControl
	}
	operands := instruction.Operands
	if n := len(operands); n > 0 {
		if _, isMemory := operands[n-1].(asm.Memory); isMemory {
			return StageMemory
		}
	}
	for _, operand := range operands {
		switch o := operand.(type) {
		case asm.Register:
			if o.Class == asm.ClassV {
				return StageVector
			}
		case asm.RegisterList:
			for _, reg := range o.Regs {
				if reg.Class == asm.ClassV {
					return StageVector
				}
			}
		}
	}
	return StageInteger
}

// Model says where the validator takes the instruction and whether it
// models it there: whether that stage names its mnemonic.
func (v *Validator) Model(instruction asm.Instruction) (stage, model string) {
	stage = v.Stage(instruction)
	return stage, v.ModelAt(stage, instruction.Mnemonic)
}

// ModelAt says whether a stage models a mnemonic, an instruction's or a
// form's: a form spells the conditional branch `b.cond`.
func (v *Validator) ModelAt(stage, mnemonic string) string {
	if mnemonic == conditionalBranchForm {
		mnemonic = conditionalBranch
	}
	if v.stages[stage][mnemonic] {
		return Modeled
	}
	return EmittedOnly
}

// UnreadCondition is the condition code of the instruction when the
// executor does not read it, and "" otherwise: a conditional branch
// carries its code beside its mnemonic and a select as an operand. The
// shape of a form says that there is a condition and not which, so a code
// the validator refuses would enter a list unseen; the census holds the
// codes apart (README.md, "What the shape tells apart").
func (v *Validator) UnreadCondition(instruction asm.Instruction) string {
	if instruction.Mnemonic == conditionalBranch && instruction.Cond != "al" && instruction.Cond != "nv" && !v.conditions[instruction.Cond] {
		return instruction.Cond
	}
	for _, operand := range instruction.Operands {
		if condition, isCondition := operand.(asm.Condition); isCondition && !v.conditions[condition.Code] {
			return condition.Code
		}
	}
	return ""
}

// Has reports a stage of the validator.
func (v *Validator) Has(stage string) bool {
	_, has := v.stages[stage]
	return has
}

// harvester reads mnemonics out of the declarations of a package.
type harvester struct {
	functions map[string]*ast.FuncDecl
	// literals are the package's variables whose value is a composite
	// literal: a map keyed by mnemonic is read through them.
	literals map[string]*ast.CompositeLit
}

// functionKey names a declaration: a method by its receiver's type.
func functionKey(decl *ast.FuncDecl) string {
	if decl.Recv == nil || len(decl.Recv.List) == 0 {
		return decl.Name.Name
	}
	receiver := decl.Recv.List[0].Type
	if star, isPointer := receiver.(*ast.StarExpr); isPointer {
		receiver = star.X
	}
	if name, isName := receiver.(*ast.Ident); isName {
		return name.Name + "." + decl.Name.Name
	}
	return decl.Name.Name
}

// collect adds to out the mnemonics a function takes: the string literals
// it compares a mnemonic with. A mnemonic is `x.Mnemonic`, a parameter the
// caller passed a mnemonic in (mnemonicParams, by position), or a variable
// assigned from one. The comparisons are the cases of a switch on a
// mnemonic and, with follow, `==` and `!=` and an index into a map: one
// written in place, or a variable of the package. A case that only
// refuses is not a model, and its mnemonics are left out (refuses). With
// follow, a function the body calls with an instruction of its own, or
// with a mnemonic, is collected too, when it answers as a step function
// or a predicate does: with a truth value last.
func (h *harvester) collect(decl *ast.FuncDecl, mnemonicParams []int, follow bool, out, visited map[string]bool) {
	key := functionKey(decl) + fmt.Sprint(mnemonicParams)
	if decl.Body == nil || visited[key] {
		return
	}
	visited[key] = true
	mnemonics := map[string]bool{}    // identifiers that hold a mnemonic
	instructions := map[string]bool{} // identifiers that hold an instruction
	position := 0
	for _, field := range decl.Type.Params.List {
		for _, name := range field.Names {
			for _, at := range mnemonicParams {
				if at == position {
					mnemonics[name.Name] = true
				}
			}
			if typeName, isName := field.Type.(*ast.Ident); isName && typeName.Name == "Instruction" {
				instructions[name.Name] = true
			}
			position++
		}
	}
	isMnemonic := func(expr ast.Expr) bool {
		switch e := expr.(type) {
		case *ast.Ident:
			return mnemonics[e.Name]
		case *ast.SelectorExpr:
			return e.Sel.Name == "Mnemonic"
		}
		return false
	}
	// Assignments first: `name := instr.Mnemonic` anywhere in the body
	// makes name a mnemonic for the whole of it.
	ast.Inspect(decl.Body, func(node ast.Node) bool {
		if assign, isAssign := node.(*ast.AssignStmt); isAssign && len(assign.Lhs) == len(assign.Rhs) {
			for i, rhs := range assign.Rhs {
				if name, isName := assign.Lhs[i].(*ast.Ident); isName && isMnemonic(rhs) {
					mnemonics[name.Name] = true
				}
			}
		}
		return true
	})
	add := func(expr ast.Expr) {
		if literal, isLiteral := expr.(*ast.BasicLit); isLiteral && literal.Kind == token.STRING {
			if text, err := strconv.Unquote(literal.Value); err == nil && text != "" {
				out[text] = true
			}
		}
	}
	ast.Inspect(decl.Body, func(node ast.Node) bool {
		switch n := node.(type) {
		case *ast.SwitchStmt:
			if n.Tag != nil && isMnemonic(n.Tag) {
				for _, statement := range n.Body.List {
					if clause, isClause := statement.(*ast.CaseClause); isClause && !refuses(clause) {
						for _, expr := range clause.List {
							add(expr)
						}
					}
				}
			}
		case *ast.BinaryExpr:
			if follow && (n.Op == token.EQL || n.Op == token.NEQ) {
				if isMnemonic(n.X) {
					add(n.Y)
				}
				if isMnemonic(n.Y) {
					add(n.X)
				}
			}
		case *ast.IndexExpr:
			if !follow || !isMnemonic(n.Index) {
				break
			}
			switch table := n.X.(type) {
			case *ast.CompositeLit:
				for _, key := range stringKeys(table) {
					out[key] = true
				}
			case *ast.Ident:
				if literal, declared := h.literals[table.Name]; declared {
					for _, key := range stringKeys(literal) {
						out[key] = true
					}
				}
			}
		case *ast.CallExpr:
			if !follow {
				break
			}
			var passed []int
			instruction := false
			for i, argument := range n.Args {
				if isMnemonic(argument) {
					passed = append(passed, i)
				}
				if name, isName := argument.(*ast.Ident); isName && instructions[name.Name] {
					instruction = true
				}
			}
			if !instruction && len(passed) == 0 {
				break
			}
			if callee := h.callee(decl, n.Fun); callee != nil && answersLast(callee) {
				h.collect(callee, passed, follow, out, visited)
			}
		}
		return true
	})
}

// refuses reports a case that has no model behind it: it ends in a
// return, and every return in it answers false. The validator names some
// mnemonics only to say why it does not take them (`svc`: "control leaves
// the verified body"); a case that can fall out of its switch, or that
// returns anything but a plain false, may take the instruction.
func refuses(clause *ast.CaseClause) bool {
	if len(clause.Body) == 0 {
		return false
	}
	if _, ends := clause.Body[len(clause.Body)-1].(*ast.ReturnStmt); !ends {
		return false
	}
	refused := true
	for _, statement := range clause.Body {
		ast.Inspect(statement, func(node ast.Node) bool {
			if _, isFunction := node.(*ast.FuncLit); isFunction {
				return false // a closure's returns are its own
			}
			if ret, isReturn := node.(*ast.ReturnStmt); isReturn {
				if n := len(ret.Results); n == 0 {
					refused = false
				} else if last, isName := ret.Results[n-1].(*ast.Ident); !isName || last.Name != "false" {
					refused = false
				}
			}
			return true
		})
	}
	return refused
}

// answersLast reports a function whose last result is a truth value: a
// step function (reason, ok), or a predicate over mnemonics.
func answersLast(decl *ast.FuncDecl) bool {
	results := decl.Type.Results
	if results == nil || len(results.List) == 0 {
		return false
	}
	last, isName := results.List[len(results.List)-1].Type.(*ast.Ident)
	return isName && last.Name == "bool"
}

// callee is the declaration a call names: a function of the package, or a
// method of the caller's own receiver type.
func (h *harvester) callee(caller *ast.FuncDecl, fun ast.Expr) *ast.FuncDecl {
	switch f := fun.(type) {
	case *ast.Ident:
		return h.functions[f.Name]
	case *ast.SelectorExpr:
		key := functionKey(caller)
		if dot := strings.IndexByte(key, '.'); dot > 0 {
			if method, declared := h.functions[key[:dot]+"."+f.Sel.Name]; declared {
				return method
			}
		}
	}
	return nil
}

// stringKeys are the string keys of a map literal, and the string
// elements of a list.
func stringKeys(literal *ast.CompositeLit) []string {
	var keys []string
	for _, element := range literal.Elts {
		expr := element
		if pair, isPair := element.(*ast.KeyValueExpr); isPair {
			expr = pair.Key
		}
		if basic, isBasic := expr.(*ast.BasicLit); isBasic && basic.Kind == token.STRING {
			if text, err := strconv.Unquote(basic.Value); err == nil {
				keys = append(keys, text)
			}
		}
	}
	return keys
}
