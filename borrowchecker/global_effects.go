package borrowchecker

import (
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// Each present owner maps to its strongest access (false for a read, true
// for a write). A call must respect the caller's live views and spans,
// including borrows taken while evaluating its arguments.
func (bc *BorrowChecker) collectGlobalAccesses(program *ast.Program, env *typechecker.TypeEnvironment) {
	bc.globalAccesses = make(map[string]map[string]bool)
	bc.globalOwners = make(map[string]bool)
	bc.callBindings = nil
	bc.refinements = make(map[string]*ast.ADTType)
	bc.refinementReaches = make(map[string]*predicateReach)
	functions := make(map[string]*ast.FunctionStatement)
	calls := make(map[string]map[string]bool)
	for _, statement := range program.Statements {
		switch node := statement.(type) {
		case *ast.VariableDeclaration:
			// A generated text literal is reachable only through read-only
			// views. Its backing has no source-level global name.
			if !node.LiteralStorage && ownsArrayStorage(env.CheckedDeclarationType(node)) {
				bc.globalOwners[node.Name.Value] = true
				// A top-level owner is visible to every function, above or
				// below its declaration (ml F24): register it before the
				// walk, which re-registers it in place.
				bc.ownerStates[node.Name.Value] = Free
			}
		case *ast.FunctionStatement:
			functions[typechecker.CallableBindingName(node)] = node
		case *ast.ADTType:
			if node.Refinement != nil && node.Name != nil {
				bc.refinements[node.Name.Value] = node
			}
		}
	}
	if len(bc.globalOwners) == 0 {
		return
	}
	var visited []*ast.InvocationExpression
	for name, fn := range functions {
		accesses := make(map[string]bool)
		callees := make(map[string]bool)
		bc.globalAccesses[name] = accesses
		calls[name] = callees
		var walk func(ast.Node)
		// masked counts the bindings in scope that hide a global owner of
		// the same name: a parameter, a receiver, a local from its
		// declaration to the end of its block, a match arm's binding, a
		// quantifier's binder. The root package forbids such shadowing,
		// but a function of another package may name a parameter after a
		// root global (`storage` in stdlib/rings.oak), and that parameter
		// is not the global.
		masked := make(map[string]int)
		// spelled lists the global owners that a binding of this function
		// hides. Every binding form comes into scope through bind.
		var spelled []string
		bind := func(name string) {
			masked[name]++
			if bc.globalOwners[name] {
				spelled = append(spelled, name)
			}
		}
		hide := func(names ...string) func() {
			for _, name := range names {
				bind(name)
			}
			return func() {
				for _, name := range names {
					masked[name]--
				}
			}
		}
		// self is the name the type checker binds in the function's own
		// body, for recursion. visited are the calls of the body, and
		// through those among them whose callee is a value in scope.
		self := ""
		if fn.Name != nil {
			self = fn.Name.Value
		}
		visited = visited[:0]
		var through map[*ast.InvocationExpression]bool
		mark := func(expr ast.Expression) {
			for {
				switch value := expr.(type) {
				case *ast.Identifier:
					if bc.globalOwners[value.Value] && masked[value.Value] == 0 {
						accesses[value.Value] = true
					}
					return
				case *ast.IndexExpression:
					expr = value.Left
				case *ast.PrefixExpression:
					expr = value.Right
				default:
					return
				}
			}
		}
		walk = func(node ast.Node) {
			switch value := node.(type) {
			case *ast.Identifier:
				if bc.globalOwners[value.Value] && masked[value.Value] == 0 {
					if _, recorded := accesses[value.Value]; !recorded {
						accesses[value.Value] = false
					}
				}
			case *ast.BlockExpression:
				if value.Block != nil {
					walk(value.Block)
				}
			case *ast.BlockStatement:
				if value == nil {
					return
				}
				var declared []string
				for _, stmt := range value.Statements {
					walk(stmt)
					if decl, local := stmt.(*ast.VariableDeclaration); local && decl.Name != nil {
						bind(decl.Name.Value)
						declared = append(declared, decl.Name.Value)
					}
				}
				for _, name := range declared {
					masked[name]--
				}
			case *ast.ExpressionStatement:
				walk(value.Expression)
			case *ast.VariableDeclaration:
				walk(value.Value)
			case *ast.AssignmentStatement:
				mark(value.Name)
				walk(value.Value)
			case *ast.IndexAssignmentStatement:
				mark(value.Target.Left)
				walk(value.Target)
				walk(value.Value)
			case *ast.InvocationExpression:
				visited = append(visited, value)
				if root, write, atomic := atomicCellAccess(value); atomic {
					// No callee edge: the operation reaches its cell and
					// nothing else. Walking the operands below records a
					// read of a named owner; a store strengthens it.
					if write && bc.globalOwners[root] && masked[root] == 0 {
						accesses[root] = true
					}
				} else if value.ResolvedMethod != "" {
					callees[value.ResolvedMethod] = true
					walk(value.Function)
				} else if id, ok := value.Function.(*ast.Identifier); ok {
					if value.CheckedBinding == ast.CallValue && id.Value != self {
						// The type checker resolved the callee to a value in
						// scope and not to the package's binding of the
						// name: a function value, or a function this body
						// declares. No function of the program that happens
						// to be spelled the same stands in for it. The
						// checker resolves a function's call of itself in
						// the function's own scope too, and that call is
						// the function of the program.
						callees["$indirect"] = true
						if through == nil {
							through = make(map[*ast.InvocationExpression]bool)
						}
						through[value] = true
					} else if value.CheckedBinding == ast.CallRefinement {
						// The checked construction of a refinement
						// (docs/spec/20-types.md section 12) runs its
						// predicate and nothing else: it reaches what
						// the predicate reaches (refinement_reach.go).
						// Its name is a type's, and was looked up among
						// the functions and the builtins: under a
						// builtin's name the construction read as the
						// builtin, which reaches nothing, and under any
						// other as a call of something unknown, which
						// may write every owner.
						reach := bc.reachOfRefinement(id.Value)
						if reach.unknown {
							callees["$indirect"] = true
						}
						for owner := range reach.reads {
							if _, recorded := accesses[owner]; !recorded && masked[owner] == 0 {
								accesses[owner] = false
							}
						}
					} else {
						callees[id.Value] = true
						if builtinCall(value, "span") && len(value.Arguments) == 1 {
							mark(value.Arguments[0])
						}
					}
				} else if env.CheckedSIMDOperation(value) == "" {
					callees["$indirect"] = true
					walk(value.Function)
				}
				for _, arg := range value.Arguments {
					walk(arg)
				}
			case *ast.IndexExpression:
				walk(value.Left)
				if !value.Dot {
					walk(value.Index)
				}
			case *ast.SliceExpression:
				walk(value.Seq)
				walk(value.Low)
				walk(value.High)
			case *ast.PrefixExpression:
				walk(value.Right)
			case *ast.InfixExpression:
				walk(value.Left)
				walk(value.Right)
			case *ast.RecordLiteral:
				for _, field := range value.Fields {
					walk(field)
				}
			case *ast.ArrayLiteral:
				for _, element := range value.Elements {
					walk(element)
				}
			case *ast.VariantExpression:
				walk(value.Payload)
			case *ast.QuantifierExpression:
				for _, binder := range value.Binders {
					bind(binder.Name.Value)
				}
				walk(value.Body)
				for _, binder := range value.Binders {
					masked[binder.Name.Value]--
				}
			case *ast.MatchExpression:
				walk(value.Scrutinee)
				for _, arm := range value.Arms {
					unhide := hide(armBindingNames(arm.Pattern)...)
					walk(arm.Body)
					unhide()
				}
			case *ast.WhileStatement:
				walk(value.Condition)
				walk(value.Body)
			case *ast.IfStatement:
				walk(value.Condition)
				walk(value.Consequence)
				if value.Alternative != nil {
					walk(value.Alternative)
				}
			case *ast.UnsafeBlock:
				walk(value.Body)
			case *ast.FunctionStatement:
				// What a template declared in the body reads and writes
				// is read and written by its instances, which are
				// functions of their own (typechecker.DeclaresTemplate): a
				// store to a global owner in a generic function that
				// nothing instantiates made every caller of the function
				// around it one that writes the owner.
				if typechecker.DeclaresTemplate(value) {
					return
				}
				unhide := hide(parameterNames(value)...)
				walk(value.Body)
				unhide()
			case *ast.FunctionLiteral:
				var names []string
				for _, argument := range value.Arguments {
					if argument != nil {
						names = append(names, argument.Value)
					}
				}
				unhide := hide(names...)
				walk(value.Body)
				unhide()
			}
		}
		hide(parameterNames(fn)...)
		walk(fn.Body)
		if fn.ExternSymbol != "" {
			callees["$external"] = true
		}
		bc.recordCallBindings(visited, through, spelled, accesses)
	}
	bc.propagateGlobalAccesses(calls)
}

// callBinding is what the summary's walk of a function body resolved at one
// of its calls. The check of the call reads it, so that it too takes no
// binding of the body for a function of the program or for a global.
type callBinding struct {
	// indirect marks a call whose callee is a value in scope: a function
	// value, or a function the body declares.
	indirect bool
	// locals are the global owners that a binding of the enclosing
	// function hides and that the function never names. Its loans under
	// that spelling are loans of its own binding, and it holds none of
	// the global, which it would have to name to borrow.
	locals map[string]bool
}

// recordCallBindings keeps a callBinding for each call of a function body
// that has one. accesses are the owners the body names itself, before the
// effects of its callees are merged in.
func (bc *BorrowChecker) recordCallBindings(calls []*ast.InvocationExpression, through map[*ast.InvocationExpression]bool, spelled []string, accesses map[string]bool) {
	var locals map[string]bool
	for _, name := range spelled {
		if _, named := accesses[name]; !named {
			if locals == nil {
				locals = make(map[string]bool)
			}
			locals[name] = true
		}
	}
	if locals == nil && through == nil {
		return
	}
	if bc.callBindings == nil {
		bc.callBindings = make(map[*ast.InvocationExpression]callBinding)
	}
	for _, call := range calls {
		if through[call] || locals != nil {
			bc.callBindings[call] = callBinding{indirect: through[call], locals: locals}
		}
	}
}

// Propagate only changes to a callee's callers. Each (function, owner)
// entry can grow from absent to read to write, including around cycles.
// At convergence every caller covers every callee's effects, the premise
// of Oak.GlobalBorrowEffects.call_respects_live_loan.
func (bc *BorrowChecker) propagateGlobalAccesses(calls map[string]map[string]bool) {
	callers := make(map[string][]string)
	pending := make([]string, 0, len(calls))
	queued := make(map[string]bool)
	for name, callees := range calls {
		for callee := range callees {
			if _, known := bc.globalAccesses[callee]; known {
				callers[callee] = append(callers[callee], name)
			} else if !pureBorrowBuiltin(callee) {
				mergeGlobalAccesses(bc.globalAccesses[name], bc.globalOwners)
			}
		}
		if len(bc.globalAccesses[name]) != 0 {
			pending = append(pending, name)
			queued[name] = true
		}
	}
	for len(pending) != 0 {
		last := len(pending) - 1
		name := pending[last]
		pending = pending[:last]
		queued[name] = false
		for _, caller := range callers[name] {
			if mergeGlobalAccesses(bc.globalAccesses[caller], bc.globalAccesses[name]) && !queued[caller] {
				pending = append(pending, caller)
				queued[caller] = true
			}
		}
	}
}

// A present false entry records a read. Merging a write strengthens it.
func mergeGlobalAccesses(into, from map[string]bool) bool {
	changed := false
	for owner, write := range from {
		if old, seen := into[owner]; !seen || (write && !old) {
			into[owner] = write
			changed = true
		}
	}
	return changed
}

func pureBorrowBuiltin(name string) bool {
	parts := strings.Split(name, "_")
	if len(parts) == 3 && scalarIntegerName(parts[0]) && scalarIntegerName(parts[2]) {
		switch parts[1] {
		case "trunc", "checked", "saturating", "bits", "round":
			return true
		}
	}
	// Floating-point intrinsics are pure (docs/spec/20-types.md section
	// 11.3.5); a program function of the same name has its own entry in
	// globalAccesses and is consulted first.
	if typechecker.FloatIntrinsicName(name) {
		return true
	}
	switch name {
	case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64",
		"int", "uint", "uptr", "iptr", "f32", "f64", "byte", "rune",
		"len", "assert", "assert_eq", "assert_ne", "is_valid_utf8", "volatile_zero", "str_from_utf8", "str_bytes",
		"view", "span", "subslice", "view_as", "span_as",
		"address_of", "size_of", "align_of", "offset_of", "static_assert":
		return true
	}
	return false
}

func scalarIntegerName(name string) bool {
	switch name {
	case "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "f32", "f64":
		return true
	}
	return false
}

// atomicCellAccess classifies a call to an atomic builtin by the storage it
// accesses: the cell its first operand names and nothing else
// (docs/spec/65-machine-memory.md section 1). The operand is a storage path
// and root is the binding it starts from. Where root is a span, the cell is
// storage a caller lent, which that loan already accounts for. Where root
// is an owner, the operation is an access of that owner, which the loans
// held by a caller govern (docs/spec/50-borrowing.md section 2). A fence
// names no storage and has no root. write reports an operation that may
// store to the cell; a load only reads it.
//
// An identifier spelling an atomic builtin is that builtin even where the
// program declares a function of the same name, because the type checker
// resolves the builtin first. Every other call, and a builtin whose kind,
// operand count or cell operand is not one classified here, reports false
// and keeps the conservative summary of an unknown callee.
func atomicCellAccess(call *ast.InvocationExpression) (root string, write, atomic bool) {
	name, builtin := builtinCallee(call)
	if !builtin {
		return "", false, false
	}
	spec, recognized := semir.LookupAtomicBuiltin(name)
	if !recognized || len(call.Arguments) != int(spec.Arity) {
		return "", false, false
	}
	switch spec.Kind {
	case semir.AtomicBuiltinFence:
		return "", false, true
	case semir.AtomicBuiltinLoad:
	case semir.AtomicBuiltinStore, semir.AtomicBuiltinFetchAdd, semir.AtomicBuiltinExchange, semir.AtomicBuiltinCompareExchange,
		semir.AtomicBuiltinFetchSub, semir.AtomicBuiltinFetchAnd, semir.AtomicBuiltinFetchOr, semir.AtomicBuiltinFetchXor:
		write = true
	default:
		return "", false, false
	}
	// The identifier under the path's field and element accesses.
	path := call.Arguments[0]
	for {
		switch value := path.(type) {
		case *ast.Identifier:
			return value.Value, write, true
		case *ast.IndexExpression:
			path = value.Left
		default:
			return "", false, false
		}
	}
}

func (bc *BorrowChecker) checkCallGlobalAccesses(call *ast.InvocationExpression, env *typechecker.TypeEnvironment) {
	if len(bc.globalOwners) == 0 || (len(bc.activeBorrows) == 0 && len(bc.consumedOwners) == 0) || env.CheckedSIMDOperation(call) != "" {
		return
	}
	effects := bc.globalOwners
	callee := call.ResolvedMethod
	if id, direct := call.Function.(*ast.Identifier); direct {
		callee = id.Value
	}
	binding := bc.callBindings[call]
	if id, direct := call.Function.(*ast.Identifier); direct && call.CheckedBinding == ast.CallRefinement {
		// The construction of a refinement reaches what its predicate
		// reaches (refinement_reach.go), which is known unless the
		// predicate holds a call the summary cannot follow. Its name is
		// a type's: no function's and no builtin's.
		callee = ""
		if reach := bc.reachOfRefinement(id.Value); !reach.unknown {
			effects = reach.reads
		}
	}
	if root, write, atomic := atomicCellAccess(call); atomic {
		// The operation accesses the owner it names and no other. A cell
		// reached through a span is the loan that span already holds.
		if !bc.globalOwners[root] {
			return
		}
		effects = map[string]bool{root: write}
	} else if binding.indirect {
		// Nothing is known of a call through a value: it may reach every
		// global owner.
	} else if callee != "" {
		if known, exists := bc.globalAccesses[callee]; exists {
			effects = known
		} else if pureBorrowBuiltin(callee) {
			return
		}
	}
	// Most globals remain free. Only order the owners for which this
	// call might actually issue a diagnostic.
	var names []string
	for owner, write := range effects {
		if binding.locals[owner] {
			continue
		}
		state := bc.ownerStates[owner]
		if state == UniqueWrite || (state == SharedRead && write) || bc.consumedOwners[owner] != nil {
			names = append(names, owner)
		}
	}
	sort.Strings(names)
	for _, owner := range names {
		bc.checkIdentifierUse(call, owner, env, effects[owner])
	}
}

// parameterNames are the names a function binds for its body: its
// parameters and its receiver.
func parameterNames(fn *ast.FunctionStatement) []string {
	var names []string
	if fn.Receiver != nil && fn.Receiver.Name != nil {
		names = append(names, fn.Receiver.Name.Value)
	}
	for _, parameter := range fn.Parameters {
		if parameter != nil && parameter.Name != nil {
			names = append(names, parameter.Name.Value)
		}
	}
	return names
}

// armBindingNames are the names a match arm's pattern binds for its body.
func armBindingNames(pattern ast.Pattern) []string {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		if p.Name != nil {
			return []string{p.Name.Value}
		}
	case *ast.VariantPattern:
		return armBindingNames(p.Payload)
	}
	return nil
}
