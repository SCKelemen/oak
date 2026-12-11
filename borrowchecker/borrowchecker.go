package borrowchecker

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// BorrowState represents the borrow state of an owned array
type BorrowState int

const (
	// Free means no active borrows
	Free BorrowState = iota
	// SharedRead means one or more read-only borrows (View/[]T)
	SharedRead
	// UniqueWrite means one or more writable borrows (Span/[*]T)
	// With region-level disjointness, multiple spans can coexist if regions don't overlap
	UniqueWrite
)

func (bs BorrowState) String() string {
	switch bs {
	case Free:
		return "Free"
	case SharedRead:
		return "SharedRead"
	case UniqueWrite:
		return "UniqueWrite"
	default:
		return fmt.Sprintf("BorrowState(%d)", int(bs))
	}
}

// borrowKind represents the kind of borrow (view or span)
type borrowKind int

const (
	BorrowView borrowKind = iota // []T - read-only view
	BorrowSpan                   // [*]T - writable span
)

// Region represents a memory region for a borrow
// Used for region-level disjointness checks (v2 feature)
type Region struct {
	Offset int64 // Start offset in elements (0-based)
	Length int64 // Length in elements
	// nil *Region means the region is unknown (not a compile-time constant)
	// and we cannot prove disjointness
}

// borrowInfo tracks information about an active borrow
type borrowInfo struct {
	owner string // The owner variable name
	// origins is immutable. It records every possible backing owner when a
	// descriptor can select among several loans. Nil denotes owner alone.
	origins *borrowOrigins
	// backing holds additional live loans taken by this descriptor. Derived
	// descriptors share its origins but do not own its cleanup.
	backing        *[]string
	kind           borrowKind // Whether this is a view or span
	spanBackedView bool       // Read-only reborrow under an exclusive owner loan
	blockDepth     int        // Block depth where this borrow was created
	region         *Region    // Exact absolute owner region, or nil when not statically known
	origin         ast.Node   // Source expression that created this borrow, when known
	parent         string     // Immediate source borrow for a derived view/span
	// reborrows lists the live children of a span in creation order. Direct
	// use resumes when the last child ends. Overlapping readers may coexist.
	reborrows []string
}

// Access through a projected descriptor is read-only. The original span
// still holds its exclusive loan on the owner, including for subviews.
func (info borrowInfo) ownerKind() borrowKind {
	if info.spanBackedView {
		return BorrowSpan
	}
	return info.kind
}

// BorrowChecker tracks borrow states and enforces borrowing rules
type BorrowChecker struct {
	staticStringFunctions map[string]bool
	declaredFunctions     map[string]bool
	// localFunctions are the functions declared inside bodies whose names
	// are in scope where the checker is, by name, innermost last
	// (borrowchecker/local_functions.go).
	localFunctions  map[string][]localFunction
	currentFunction string
	localBindings   map[string]int
	globalAccesses  map[string]map[string]bool
	globalOwners    map[string]bool
	// refinements are the refinements the program declares, by name, and
	// refinementReaches what the predicate of each reaches
	// (borrowchecker/refinement_reach.go).
	refinements       map[string]*ast.ADTType
	refinementReaches map[string]*predicateReach
	// callBindings holds what the global-effects summary resolved at the
	// calls of each function body (borrowchecker/global_effects.go).
	callBindings map[*ast.InvocationExpression]callBinding
	// ownerStates maps owned array variable names to their current borrow state
	ownerStates map[string]BorrowState

	// activeBorrows tracks all active borrows with their metadata
	activeBorrows map[string]borrowInfo

	// diagnostics are the first-class borrow-checking result. Errors() remains
	// a compatibility projection for older callers and tests.
	diagnostics *diagnosticsState

	// currentBlock tracks the current block scope for lexical borrowing
	// In v1, borrows cannot escape their creation block
	currentBlockDepth int

	// pendingReturn is the region contract of the function being checked
	// (borrowchecker/regions.go): its body's result must borrow from the
	// named parameter, checked while the body's borrows are still live.
	pendingReturn *regionContract
	// returnBindings preserves lexical origins after a match arm or block ends.
	returnBindings map[*ast.Identifier]*returnBinding
	// Private descriptor keys must also be fresh across nested functions.
	nextBorrowScope uint64
	// checking is the statement being checked, where a diagnostic that
	// has no node of its own is reported (reportBorrow).
	checking ast.Statement

	// unsafeDepth tracks lexical unsafe-block nesting (Oak.Unsafe.Scope).
	// Inside an unsafe boundary the checker may admit exactly the
	// writable-disjointness assumption, recording it as an auditable
	// warning; every other invariant remains checked.
	unsafeDepth int
	// bufferOwners names the owners that hold a Buffer — a Buffer binding
	// or a record with a Buffer field (docs/spec/92-ffi.md section 2.8.6);
	// named as a record literal's field value, such an owner moves.
	bufferOwners map[string]bool
	// consumedOwners names the Buffer bindings c.disown has handed back
	// (docs/spec/92-ffi.md section 2.8); any later use is rejected.
	consumedOwners map[string]ast.Node
	// A break transfers custody to its nearest loop's exit.
	custodyLoop    *custodyLoop
	custodyStopped bool
	// Quantifier binders are fresh scalar names in the body.
	quantifierScalars map[string]int
	// blockValues is what the rule for the value of a block knows
	// (borrowchecker/block_value.go).
	blockValues blockValueState
}

// New creates a new borrow checker
func New() *BorrowChecker {
	return &BorrowChecker{
		ownerStates:   make(map[string]BorrowState),
		activeBorrows: make(map[string]borrowInfo),
		diagnostics:   newDiagnosticsState(),
	}
}

// Errors returns a compatibility text projection of first-class diagnostics.
func (bc *BorrowChecker) Errors() []string {
	return bc.diagnostics.errorStrings()
}

// ClearErrors clears all borrow diagnostics.
func (bc *BorrowChecker) ClearErrors() {
	bc.diagnostics.clear()
}

// addError is the migration fallback for borrow checks that have not yet been
// assigned a specific stable code. New checks should call reportBorrow. The
// node is what the message is about: the call, or the argument it names.
func (bc *BorrowChecker) addError(node ast.Node, msg string) {
	bc.reportBorrow(node, CodeBorrowGeneric, msg)
}

// CheckProgram performs borrow checking on a program
func (bc *BorrowChecker) CheckProgram(program *ast.Program, env *typechecker.TypeEnvironment) {
	bc.ClearErrors()
	bc.ownerStates = make(map[string]BorrowState)
	bc.bufferOwners = make(map[string]bool)
	bc.activeBorrows = make(map[string]borrowInfo)
	bc.currentBlockDepth = 0
	bc.custodyLoop = nil
	bc.custodyStopped = false
	bc.quantifierScalars = nil
	bc.unsafeDepth = 0
	bc.consumedOwners = nil
	bc.staticStringFunctions = make(map[string]bool)
	bc.declaredFunctions = make(map[string]bool)
	bc.localFunctions = nil
	bc.currentFunction = ""
	bc.localBindings = nil
	bc.collectGlobalAccesses(program, env)
	for _, statement := range program.Statements {
		if fn, ok := statement.(*ast.FunctionStatement); ok && fn.Name != nil {
			key := typechecker.CallableBindingName(fn)
			if fn.ExternSymbol == "" {
				bc.declaredFunctions[key] = true
			}
			if literalStringResult(fn.Body) {
				bc.staticStringFunctions[key] = true
			}
		}
	}

	for _, stmt := range program.Statements {
		bc.checkStatement(stmt, env)
	}
}

// checkStatement checks a statement for borrow violations
func (bc *BorrowChecker) checkStatement(stmt ast.Statement, env *typechecker.TypeEnvironment) {
	outer := bc.checking
	bc.checking = stmt
	defer func() { bc.checking = outer }()
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		bc.checkVariableDeclaration(s, env)
	case *ast.ExpressionStatement:
		bc.checkExpression(s.Expression, env)
	case *ast.BlockStatement:
		bc.checkBlockStatement(s, env)
	case *ast.FunctionStatement:
		bc.checkFunctionStatement(s, env)
	case *ast.WhileStatement:
		bc.checkWhileStatement(s, env)
	case *ast.BreakStatement:
		bc.breakCustody()
	case *ast.IfStatement:
		bc.checkIfStatement(s, env)
	case *ast.AssignmentStatement:
		bc.checkAssignmentStatement(s, env)
	case *ast.UnsafeBlock:
		bc.checkUnsafeBlock(s, env)
	case *ast.IndexAssignmentStatement:
		bc.checkIndexAssignmentStatement(s, env)
	default:
		// Other statement types don't affect borrowing
	}
}

// checkUnsafeBlock checks an unsafe boundary (Oak.Unsafe): the body is
// checked like any block — unsafe does not disable checking — but while the
// boundary is open, the writable-disjointness obligation may be admitted as
// a recorded assumption instead of proven.
func (bc *BorrowChecker) checkUnsafeBlock(stmt *ast.UnsafeBlock, env *typechecker.TypeEnvironment) {
	if stmt == nil || stmt.Body == nil {
		return
	}
	bc.unsafeDepth++
	bc.checkBlockStatement(stmt.Body, env)
	bc.unsafeDepth--
}

// checkBlockStatement handles block scoping for lexical borrowing
func (bc *BorrowChecker) checkBlockStatement(block *ast.BlockStatement, env *typechecker.TypeEnvironment) {
	bc.checkBlock(block, env, false)
}

// checkBlock checks a block's statements under block scoping. yieldsValue
// says that the block stands where an expression does and that its value is
// used: such a value may not borrow what the block declares
// (borrowchecker/block_value.go), which is decided here, while the block's
// locals and borrows are still live.
func (bc *BorrowChecker) checkBlock(block *ast.BlockStatement, env *typechecker.TypeEnvironment, yieldsValue bool) {
	bc.currentBlockDepth++
	defer func() {
		// At end of block, drop all borrows created in this block
		bc.dropBorrowsInCurrentBlock()
		bc.currentBlockDepth--
	}()

	var bufferLocals []string
	var blockLocals []string
	var blockFunctions []string
	var declared []string
	last := len(block.Statements) - 1
	for i, stmt := range block.Statements {
		if bc.custodyStopped {
			break
		}
		// The value of a statement is used only where it is the last of a
		// block that stands where an expression does.
		if unused, ok := stmt.(*ast.ExpressionStatement); ok && (unused.Discard || i < last || !yieldsValue) {
			bc.setValueAside(unused.Expression)
		}
		// A function declared here is in scope in its own body and from
		// here to the end of the block (borrowchecker/local_functions.go).
		if name, entered := bc.enterLocalFunction(stmt, env); entered {
			blockFunctions = append(blockFunctions, name)
		}
		bc.checkStatement(stmt, env)
		if decl, ok := stmt.(*ast.VariableDeclaration); ok && decl.Name != nil {
			declared = append(declared, decl.Name.Value)
			if bc.bufferOwners[decl.Name.Value] {
				bufferLocals = append(bufferLocals, decl.Name.Value)
			}
			if bc.currentFunction != "" {
				bc.pushLocalBinding(decl.Name.Value)
				blockLocals = append(blockLocals, decl.Name.Value)
			}
		}
	}
	defer func() {
		for _, name := range bufferLocals {
			delete(bc.bufferOwners, name)
			delete(bc.consumedOwners, name)
		}
		for _, name := range blockLocals {
			bc.popLocalBinding(name)
		}
		for _, name := range blockFunctions {
			bc.leaveLocalFunction(name)
		}
	}()
	// The function body block: its result's provenance is checked while the
	// locals it may be bound through are still live.
	if bc.pendingReturn != nil && block == bc.pendingReturn.bodyBlock && !bc.pendingReturn.checked {
		bc.checkReturnedProvenance((&ast.BlockExpression{Block: block}).Result(), bc.pendingReturn, env)
	}
	if yieldsValue && !bc.custodyStopped {
		bc.checkBlockValue(block, declared, env)
	}
}

func ownsArrayStorage(typ typechecker.Type) bool {
	if array, ok := typ.(*typechecker.ArrayType); ok {
		return !array.IsSlice && !array.IsSpan && array.Length >= 0
	}
	return typechecker.HoldsOwnedArray(typ)
}

// checkFunctionStatement handles function definitions with local scope
// Functions create a new lexical scope for borrow checking:
// - Borrows created inside the function do not affect outer scope (state is restored)
// - Functions can observe and respect outer borrows (they see current ownerStates/activeBorrows)
// - Local variables (parameters, receiver) can be owners
// - Function-local borrows are dropped when the function returns
func (bc *BorrowChecker) checkFunctionStatement(stmt *ast.FunctionStatement, env *typechecker.TypeEnvironment) {
	// Check for nil function statement or name before altering checker state.
	if stmt == nil || stmt.Name == nil {
		return
	}
	// A template declared inside a body is checked as its instances, as
	// one of the package is (docs/spec/20-types.md section 11.2): the
	// checker replaces a template by its instances and leaves the
	// declaration of this one in the body beside them, typed by nothing
	// (typechecker.DeclaresTemplate). Read as it is declared, its
	// parameters and locals have no types here: `view(&a)` over a local
	// `[2]T` was refused as a borrow of no owner (OAK-B0000), in a generic
	// function that builds at package level, and a conflict of borrows in
	// one that nothing instantiates was the program's.
	if typechecker.DeclaresTemplate(stmt) {
		return
	}
	// Extern bindings have no Oak body and their c.* signatures carry no
	// borrowable owners: foreign pointers are opaque (docs/spec/92-ffi.md).
	if stmt.ExternSymbol != "" {
		return
	}

	// Save current borrow checker state
	// We snapshot state so borrows created inside don't leak out, but functions
	// can still see and respect outer borrows (e.g., can't take a span of an
	// outer owner that already has a view)

	// Save current state
	savedOwnerStates := make(map[string]BorrowState)
	for k, v := range bc.ownerStates {
		savedOwnerStates[k] = v
	}
	savedActiveBorrows := make(map[string]borrowInfo)
	for k, v := range bc.activeBorrows {
		savedActiveBorrows[k] = v
	}
	savedBufferOwners := make(map[string]bool)
	for k, v := range bc.bufferOwners {
		savedBufferOwners[k] = v
	}
	// Custody is per function too: a buffer handed back in one body says
	// nothing about a same-named local of the next.
	savedConsumedOwners := copyConsumed(bc.consumedOwners)
	savedLoop, savedStopped := bc.custodyLoop, bc.custodyStopped
	bc.custodyLoop, bc.custodyStopped = nil, false
	savedBlockDepth := bc.currentBlockDepth
	savedPendingReturn := bc.pendingReturn
	savedBindings := bc.returnBindings
	savedFunction := bc.currentFunction
	savedLocalBindings := bc.localBindings
	bc.returnBindings = nil
	bc.currentFunction = typechecker.CallableBindingName(stmt)
	bc.localBindings = make(map[string]int)

	// Reset to function-local state
	// We keep the outer environment for type lookups, but start fresh for borrows
	bc.currentBlockDepth = 0

	// The typechecker should have registered them in the function's environment
	// We need to get that environment - for now, we'll check types from the AST
	funcEnv := typechecker.NewEnclosedTypeEnvironment(env)

	// Register receiver if present
	if stmt.Receiver != nil && stmt.Receiver.Name != nil {
		bc.pushLocalBinding(stmt.Receiver.Name.Value)
		receiverType := bc.parseTypeFromAST(stmt.Receiver.Type, funcEnv)
		bc.checkAggregateType(stmt.Receiver.Type, receiverType, env, false)
		bc.registerBorrowParameter(stmt.Receiver.Name.Value, receiverType, stmt.Receiver.Type)
		if receiverType != nil {
			if ownsArrayStorage(receiverType) {
				bc.ownerStates[stmt.Receiver.Name.Value] = Free
			}
			funcEnv.SetType(stmt.Receiver.Name.Value, receiverType)
		}
	}

	// Register parameters. A record parameter carrying borrows is admitted
	// when the signature gives it a region (docs/spec/50-borrowing.md
	// section 8c): its fields become borrows of synthetic owners like a
	// view parameter's; without a region it fails closed as any aggregate.
	regions := bc.paramRegions(stmt, env)
	signature := bc.signatureOf(stmt, env)
	for index, param := range stmt.Parameters {
		if param.Name != nil {
			bc.pushLocalBinding(param.Name.Value)
		}
		paramType := bc.parseTypeFromAST(param.Type, funcEnv)
		if signature != nil && index < len(signature.Parameters) {
			paramType = signature.Parameters[index]
		}
		if index < len(regions) && regions[index] != "" && !isDirectBorrowType(paramType) && env.ContainsBorrowStorage(paramType) {
			if bc.registerRegionAggregateParameter(param.Name.Value, paramType, param.Type, env) {
				funcEnv.SetType(param.Name.Value, paramType)
				continue
			}
		}
		bc.checkAggregateType(param.Type, paramType, env, false)
		bc.registerBorrowParameter(param.Name.Value, paramType, param.Type)
		if paramType != nil {
			if ownsArrayStorage(paramType) {
				bc.ownerStates[param.Name.Value] = Free
			}
			funcEnv.SetType(param.Name.Value, paramType)
		}
	}

	// Escape discipline (docs/spec/50-borrowing.md section 5, Oak.Escape):
	// a borrow may not outlive the owner that proves its lifetime. A
	// region-indexed signature (section 8c, borrowchecker/regions.go) names
	// the parameter whose owner outlives the call and is checked by
	// provenance instead; every other view/span return is rejected.
	bc.pendingReturn = bc.returnContractFor(stmt, env)
	if bc.pendingReturn != nil && !bc.pendingReturn.checked {
		bc.returnBindings = collectReturnBindings(stmt.Body)
	}
	if body, ok := stmt.Body.(*ast.BlockExpression); ok && bc.pendingReturn != nil {
		bc.pendingReturn.bodyBlock = body.Block
	}
	// The body's value is the function's result, which the rules above
	// decide: not the rule for the value of a block.
	bc.setValueAside(stmt.Body)
	if bc.pendingReturn == nil {
		bc.checkBorrowEscape(stmt, env)
	}

	// Check function body. A block body arrives as an ast.BlockExpression
	// carrying every statement; checkExpression applies block scoping to it
	// and checks the returned provenance before the block's borrows drop.
	// An expression body is checked here, with the parameters still live.
	bc.checkExpression(stmt.Body, funcEnv)
	if bc.pendingReturn != nil {
		bc.checkReturnedProvenance(stmt.Body, bc.pendingReturn, funcEnv)
	}

	// At function end, all borrows created in the function are dropped
	// This happens automatically when we restore state

	// Restore outer state
	bc.ownerStates = savedOwnerStates
	bc.activeBorrows = savedActiveBorrows
	bc.bufferOwners = savedBufferOwners
	bc.consumedOwners = savedConsumedOwners
	bc.custodyLoop, bc.custodyStopped = savedLoop, savedStopped
	bc.currentBlockDepth = savedBlockDepth
	bc.pendingReturn = savedPendingReturn
	bc.returnBindings = savedBindings
	bc.currentFunction = savedFunction
	bc.localBindings = savedLocalBindings
}

// checkBorrowEscape rejects function signatures that would let a borrow
// escape the function proving its owner's lifetime. Implementation of
// docs/spec/50-borrowing.md section 5: initially, returning a borrow is
// rejected outright; Oak.Escape proves the underlying discipline (dropping
// scope-local borrows on exit preserves owner liveness, an escaping borrow of
// a scope-local owner dangles) and that escapes of longer-lived owners are
// the sound headroom future region-indexed signatures can claim.
func (bc *BorrowChecker) checkBorrowEscape(stmt *ast.FunctionStatement, env *typechecker.TypeEnvironment) {
	resultType := env.CheckedExpressionType(stmt.Body)
	if signature := bc.signatureOf(stmt, env); signature != nil {
		resultType = signature.ReturnType
	}
	kind := returnedBorrowKind(resultType, make(map[typechecker.Type]bool))
	if _, text := resultType.(*typechecker.StringType); text && literalStringResult(stmt.Body) {
		return
	}
	if kind == "" && env.ContainsBorrowStorage(resultType) {
		kind = "borrow"
	}
	if kind == "" {
		return
	}
	var origin ast.Node = stmt.ReturnType
	if origin == nil {
		origin = stmt.Name
	}
	d := bc.reportBorrow(origin, CodeBorrowEscape,
		fmt.Sprintf("function %q returns a value containing a %s, which would let a borrow escape its owner's scope", stmt.Name.Value, kind))
	d.AddNote("borrows are lexically scoped: a view or span may not outlive the function that proves its owner's lifetime")
	d.AddHelp("return owned data, or take a caller-provided span to fill; region-indexed signatures that prove the owner outlives the call are a planned extension")
}

// parseTypeFromAST parses a type expression from the AST
// This is a helper to extract type information when we don't have the typechecker's environment
func (bc *BorrowChecker) parseTypeFromAST(typeExpr ast.Expression, env *typechecker.TypeEnvironment) typechecker.Type {
	// Try to get type from environment first (if it was already type-checked)
	if ident, ok := typeExpr.(*ast.Identifier); ok {
		if scheme, ok := env.Get(ident.Value); ok {
			return scheme.Type
		}
	}

	// For array types, try to parse from IndexExpression
	if indexExpr, ok := typeExpr.(*ast.IndexExpression); ok {
		elementType := bc.parseTypeFromAST(indexExpr.Left, env)
		if elementType == nil {
			return nil
		}

		if intLit, ok := indexExpr.Index.(*ast.IntegerLiteral); ok {
			// Fixed-size array: [N]T
			return &typechecker.ArrayType{
				Length:      intLit.Value,
				IsSlice:     false,
				IsSpan:      false,
				ElementType: elementType,
			}
		} else if ident, ok := indexExpr.Index.(*ast.Identifier); ok {
			if ident.Value == "*" {
				// Span type: [*]T
				return &typechecker.ArrayType{
					Length:      -1,
					IsSlice:     false,
					IsSpan:      true,
					ElementType: elementType,
				}
			}
			// Note: []T slice syntax is not represented as IndexExpression with empty identifier
			// This branch is dead code - slice types should be parsed from the type environment
		}
	}

	// For primitive types
	if ident, ok := typeExpr.(*ast.Identifier); ok {
		switch ident.Value {
		case "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "u128":
			return &typechecker.PrimitiveType{Name: ident.Value}
		case "string":
			return &typechecker.StringType{}
		case "Bool":
			return &typechecker.BoolType{}
		}
	}

	return nil
}

// checkAssignmentStatement handles assignments
func (bc *BorrowChecker) checkAssignmentStatement(stmt *ast.AssignmentStatement, env *typechecker.TypeEnvironment) {
	if bc.quantifierScalars[stmt.Name.Value] > 0 {
		bc.checkExpression(stmt.Value, env)
		return
	}
	bc.checkAggregateStorage(stmt.Value, env, false)
	if isDirectBorrowType(env.CheckedExpressionType(stmt.Value)) {
		bc.reportBorrow(stmt.Name, CodeBorrowReassign, "borrowed values require a new binding and cannot be assigned into an existing binding")
		return
	}
	// Borrows are immutable bindings - cannot reassign a variable that currently holds a view/span
	if info, exists := bc.activeBorrows[stmt.Name.Value]; exists {
		d := bc.reportBorrow(stmt.Name, CodeBorrowReassign,
			fmt.Sprintf("borrow %q cannot be reassigned", stmt.Name.Value))
		bc.addBorrowContext(d, stmt.Name.Value, info,
			"this binding already carries borrowed access")
		d.AddNote("views and spans are non-owning access paths tied to their backing owner")
		d.AddHelp("create a new view/span binding, or end the current borrow before reusing the name")
		return
	}

	// Check the value being assigned
	// If this creates a borrow (e.g., view(&arr) or subslice(v)), pass the target variable
	// so the borrow is tracked correctly
	bc.checkExpression(stmt.Value, env, stmt.Name.Value)

	// Check if we're assigning to an owner (which might be borrowed)
	// The left-hand side is an Identifier (assignment target)
	// This is a write operation
	bc.checkIdentifierUse(stmt.Name, stmt.Name.Value, env, true)
}

// checkIndexAssignmentStatement checks s[i] = value: writing through a span
// is a use of that borrow (suspended-reborrow rules apply); writing an owned
// array element directly is an owner write (view exclusivity applies).
func (bc *BorrowChecker) checkIndexAssignmentStatement(stmt *ast.IndexAssignmentStatement, env *typechecker.TypeEnvironment) {
	if stmt == nil || stmt.Target == nil {
		return
	}
	bc.checkAggregateStorage(stmt.Value, env, true)
	bc.checkExpression(stmt.Value, env)
	// Field names are selectors. Only bracket indices evaluate as reads.
	// The storage reached by a chain of fields and elements is written.
	var place ast.Expression = stmt.Target
	for {
		switch p := place.(type) {
		case *ast.IndexExpression:
			if p.Dot {
				bc.checkProjectedBorrowUse(p, env)
			} else {
				bc.checkExpression(p.Index, env)
			}
			place = p.Left
		case *ast.Identifier:
			bc.checkIdentifierUse(p, p.Value, env, true)
			return
		default:
			bc.checkExpression(place, env)
			return
		}
	}
}

// dropBorrowsInCurrentBlock removes borrows created in the current block
// and recomputes owner states based on remaining active borrows
func (bc *BorrowChecker) dropBorrowsInCurrentBlock() {
	for name, info := range bc.activeBorrows {
		if info.blockDepth == bc.currentBlockDepth {
			bc.dropBorrow(name)
		}
	}

	bc.recomputeOwnerStatesFromActiveBorrows()
}

// dropBorrow removes one borrow and releases its slot in the parent's live
// reborrow list; the parent becomes directly usable once that list empties.
func (bc *BorrowChecker) dropBorrow(name string) {
	info, exists := bc.activeBorrows[name]
	if !exists {
		return
	}
	if info.parent != "" {
		if parent, ok := bc.activeBorrows[info.parent]; ok {
			parent.reborrows = removeName(parent.reborrows, name)
			bc.activeBorrows[info.parent] = parent
		}
	}
	delete(bc.activeBorrows, name)
	if info.backing != nil {
		for _, backing := range *info.backing {
			bc.dropBorrow(backing)
		}
	}
}

// removeName removes the first occurrence of name, preserving creation order.
func removeName(names []string, name string) []string {
	for i, candidate := range names {
		if candidate == name {
			return append(names[:i], names[i+1:]...)
		}
	}
	return names
}

// recomputeOwnerStatesFromActiveBorrows recomputes owner states based on active borrows
// This is used both when dropping borrows at block end and when reassigning borrow variables
func (bc *BorrowChecker) recomputeOwnerStatesFromActiveBorrows() {
	// Start by marking all owners as Free
	for owner := range bc.ownerStates {
		bc.ownerStates[owner] = Free
	}

	// Scan remaining borrows and set SharedRead/UniqueWrite appropriately
	// With v2 region-level disjointness, we can have multiple spans if regions are disjoint
	hasViews := make(map[string]bool)
	hasSpans := make(map[string]bool)

	for _, info := range bc.activeBorrows {
		switch info.ownerKind() {
		case BorrowSpan:
			hasSpans[info.owner] = true
		case BorrowView:
			hasViews[info.owner] = true
		}
	}

	// Set owner states based on remaining borrows
	// (Oak.BorrowStateRefinement.ownerStateFor: the recompute rule).
	for owner := range bc.ownerStates {
		state, ok := ownerStateFor(hasViews[owner], hasSpans[owner])
		if !ok {
			// The impossible state has no abstract representation
			// (Oak.BorrowStateRefinement.both_kinds_flagged).
			// An invariant of the checker's own state has no syntax to
			// point at: it is reported at the statement being checked.
			bc.addError(bc.checking, fmt.Sprintf("owner '%s' has both views and spans (should be impossible)", owner))
			continue
		}
		bc.ownerStates[owner] = state
	}
}

// checkVariableDeclaration checks variable declarations for borrow creation
func (bc *BorrowChecker) checkVariableDeclaration(vd *ast.VariableDeclaration, env *typechecker.TypeEnvironment) {
	varName := vd.Name.Value
	declared := env.CheckedDeclarationType(vd)
	bc.bindInitializer(varName, declared, vd.Value, vd.Name, env, func() {
		bc.checkAggregateType(vd.Name, declared, env, false)
	})
	if _, text := env.CheckedDeclarationType(vd).(*typechecker.StringType); text {
		valueType := env.CheckedExpressionType(vd.Value)
		_, stringValue := valueType.(*typechecker.StringType)
		// Do not cascade lifetime errors from an already ill-typed initializer.
		if _, tracked := bc.activeBorrows[varName]; !tracked && (valueType == nil || stringValue) {
			bc.reportBorrow(vd.Name, CodeBorrowEscape, "string binding requires a literal or a tracked string borrow")
		}
	}

	// After type checking, classify the variable from the type recorded for
	// this declaration. The flat name lookup is the fallback only: a
	// top-level declaration of the same name elsewhere in the program (a
	// user function `run` beside a library local `run`) would answer for
	// the local and hide the owned array behind it.
	typ := declared
	if typ == nil {
		if typeScheme, ok := env.Get(varName); ok && typeScheme != nil {
			typ = typeScheme.Type
		}
	}
	if typ != nil {
		if arrayType, ok := typ.(*typechecker.ArrayType); ok {
			if !arrayType.IsSlice && !arrayType.IsSpan && arrayType.Length >= 0 {
				// This is an owned array [N]T - initialize its borrow state
				bc.ownerStates[varName] = Free
			}
			// Views ([]T) and spans ([*]T) are tracked as borrows, not owners
		}
		if typechecker.ContainsBufferStorage(typ) {
			// An owned foreign buffer is an owner of runtime length
			// (docs/spec/92-ffi.md section 2.8), and so is a record holding
			// one as a field (section 2.8.6): custody sits with the record.
			bc.ownerStates[varName] = Free
			bc.bufferOwners[varName] = true
			delete(bc.consumedOwners, varName)
		}
		if typechecker.HoldsOwnedArray(typ) {
			// A record holding an owned array owns that storage:
			// span(&record.field) borrows the record (section 2).
			bc.ownerStates[varName] = Free
		}
	} else if vd.Type != nil {
		// Function-local declarations are not in the surviving global
		// environment; classify owners from the checker's recorded
		// declaration type (which resolves every element type, tagged
		// unions included), falling back to the declared type's syntax.
		declared := env.CheckedDeclarationType(vd)
		if declared == nil {
			declared = bc.parseTypeFromAST(vd.Type, env)
		}
		if typechecker.ContainsBufferStorage(declared) {
			// A fresh declaration is a fresh owner: the name may have been
			// consumed in another function's body.
			bc.ownerStates[varName] = Free
			bc.bufferOwners[varName] = true
			delete(bc.consumedOwners, varName)
		}
		if arrType, ok := declared.(*typechecker.ArrayType); ok {
			if !arrType.IsSlice && !arrType.IsSpan && arrType.Length >= 0 {
				bc.ownerStates[varName] = Free
			}
		}
		if typechecker.HoldsOwnedArray(declared) {
			bc.ownerStates[varName] = Free
		}
	}
}

// bindInitializer gives name the loans its initializer carries. A
// declaration and the temporary a match holds for its scrutinee
// (borrowchecker/scrutinee.go) are bound by this one rule, so neither can
// carry a borrow the other would have tracked.
//
// A local record holding views or spans is admitted when every borrow it
// carries is accounted for (borrowchecker/aggregate_storage.go); the name
// then borrows those owners itself. A region-indexed call binds its result
// through the call (borrowchecker/regions.go). A view or span borrows what
// its expression denotes. Any other value that carries borrows fails closed:
// untraced reports it in the caller's terms.
func (bc *BorrowChecker) bindInitializer(name string, declared typechecker.Type, value ast.Expression, origin ast.Node, env *typechecker.TypeEnvironment, untraced func()) {
	boundRecord := bc.bindAggregateBorrows(name, declared, value, env)
	if !boundRecord {
		if _, _, _, isRegionCall := bc.regionCallResult(value, env); !isRegionCall {
			untraced()
		}
	}

	// Check if the value expression creates a borrow (check before we register the variable)
	before := len(bc.recorded())
	if value != nil && !boundRecord {
		bc.checkExpression(value, env, name)
		// Projection and derived expressions must retain a multi-region
		// record's selected owner even when there is no named aggregate.
		if isDirectBorrowType(declared) && bc.multipleRegionExpression(value, env) {
			if _, tracked := bc.activeBorrows[name]; !tracked {
				bc.bindMultipleRegionProjection(value, name, env)
			}
		}
	}
	if array, ok := declared.(*typechecker.ArrayType); ok && (array.IsSlice || array.IsSpan) && !bc.hasErrorSince(before) {
		bc.completeDirectBorrow(value, name, array, origin, env)
	}
}

// After checking an initializer or call argument, account for its backing
// storage if the expression itself did not introduce a loan.
func (bc *BorrowChecker) completeDirectBorrow(value ast.Expression, name string, array *typechecker.ArrayType, origin ast.Node, env *typechecker.TypeEnvironment) {
	if _, tracked := bc.activeBorrows[name]; tracked {
		return
	}
	if literal, ok := value.(*ast.ArrayLiteral); ok || value == nil {
		region := &Region{}
		if literal != nil {
			region.Length = int64(len(literal.Elements))
		}
		if array.IsSpan {
			bc.createSpanBorrowWithRegion("$storage:"+name, name, region, origin)
		} else {
			bc.createViewBorrowWithRegion("$storage:"+name, name, region, origin)
		}
		return
	}
	var sources []borrowSource
	if match, ok := value.(*ast.MatchExpression); ok {
		sources = bc.conditionalBorrowSources(match, env)
	} else {
		sources, _ = bc.sourceBorrows(value, env)
	}
	if !bc.bindBorrowSources(sources, name, array.IsSpan, value) {
		bc.reportBorrow(origin, CodeBorrowEscape, "cannot establish the backing owner of this view or span")
	}
}

// checkTypeExpression determines if a type expression represents an owned array, view, or span
func (bc *BorrowChecker) checkTypeExpression(typeExpr ast.Expression, varName string, env *typechecker.TypeEnvironment) {
	// This is handled in checkVariableDeclaration by querying the type environment
	// after type checking has resolved the type
}

// checkExpression checks an expression for borrow operations
// targetVarName is the name of the variable being assigned to (if any)
func (bc *BorrowChecker) checkExpression(expr ast.Expression, env *typechecker.TypeEnvironment, targetVarName ...string) {
	var targetVar string
	if len(targetVarName) > 0 {
		targetVar = targetVarName[0]
	}

	switch e := expr.(type) {
	case *ast.Identifier:
		if bc.quantifierScalars[e.Value] > 0 {
			return
		}
		// Check if this is using an owner while it's borrowed
		// This is a read operation (not an assignment target)
		bc.checkIdentifierUse(e, e.Value, env, false)
		bc.checkRegionFunctionValue(e, env)
		if targetVar != "" {
			if source, tracked := bc.activeBorrows[e.Value]; tracked {
				bc.createSubsliceWithRegion(e.Value, targetVar, source.region, e)
			}
		}
	case *ast.StringLiteral:
		if targetVar != "" {
			bc.createViewBorrowWithRegion("$literal:"+targetVar, targetVar, nil, e)
		}
	case *ast.SliceExpression:
		bc.checkSliceExpression(e, env, targetVar)
	case *ast.IndexExpression:
		bc.checkIndexExpression(e, env)
		if targetVar != "" && e.Dot {
			if path, ok := fieldPath(e); ok {
				if source, tracked := bc.activeBorrows[path]; tracked {
					bc.createSubsliceWithRegion(path, targetVar, source.region, e)
				}
			}
		}
	case *ast.InfixExpression:
		bc.checkExpression(e.Left, env)
		if e.Operator == "&&" || e.Operator == "||" {
			bc.checkCustodyChoices(2, func(i int) {
				if i == 1 {
					bc.checkExpression(e.Right, env)
				}
			})
		} else {
			bc.checkExpression(e.Right, env)
		}
	case *ast.PrefixExpression:
		bc.checkExpression(e.Right, env)
	case *ast.InvocationExpression:
		bc.checkInvocationExpression(e, env, targetVar)
	case *ast.QuantifierExpression:
		bc.checkQuantifier(e, env)
	case *ast.MatchExpression:
		// The value a match inspects stays borrowed until its last arm
		// ends: a binding holds its own loans, and a temporary's are held
		// here (borrowchecker/scrutinee.go).
		scrutinee, temporary := bc.holdScrutinee(e, env)
		if bc.valueSetAside(e) {
			// An arm's value is the match's value: unused where the match's
			// is, and the function's result where the match's is.
			for _, arm := range e.Arms {
				bc.setValueAside(arm.Body)
			}
		}
		bc.checkCustodyChoices(len(e.Arms), func(i int) {
			arm := e.Arms[i]
			part, binder := boundPart(arm.Pattern)
			if binder != nil {
				bc.pushLocalBinding(binder.Name.Value)
				defer bc.popLocalBinding(binder.Name.Value)
			}
			// A pattern's binder reborrows the part of the scrutinee it
			// names, a variant's payload or the whole value, for the arm
			// only (docs/spec/50-borrowing.md section 8c).
			if binder != nil && scrutinee != "" {
				bc.currentBlockDepth++
				hiddenPrefix := bc.bindPayload(withPrefix(scrutinee, part), binder.Name.Value, arm.Pattern)
				bc.checkExpression(arm.Body, env)
				bc.recordArmValue(arm.Body, env)
				bc.dropBorrowsInCurrentBlock()
				if hiddenPrefix != "" {
					bc.renameBorrows(func(name string) string { return strings.TrimPrefix(name, hiddenPrefix) })
				}
				bc.currentBlockDepth--
				return
			}
			bc.checkExpression(arm.Body, env)
		})
		if temporary {
			bc.releaseScrutinee()
		}
		if targetVar != "" && literalStringResult(e) {
			bc.createViewBorrowWithRegion("$literal-match:"+targetVar, targetVar, nil, e)
		}
	case *ast.RecordLiteral:
		if len(e.FieldOrder) == 0 {
			// Map-only ASTs have no source order. Visit every field for
			// compatibility; borrowed record bindings require an order.
			for _, field := range e.Fields {
				bc.checkRecordField(field, env)
			}
		} else {
			for _, field := range e.FieldOrder {
				bc.checkRecordField(field.Value, env)
			}
		}
	case *ast.ArrayLiteral:
		for _, element := range e.Elements {
			bc.checkExpression(element, env)
		}
	case *ast.VariantExpression:
		bc.checkExpression(e.Payload, env)
	case *ast.FunctionLiteral:
		body := &ast.BlockExpression{Block: e.Body}
		bc.setValueAside(body)
		if len(bc.activeBorrows) != 0 {
			bc.reportBorrow(e, CodeBorrowEscape, "function literals in a borrow scope require capture-lifetime analysis")
		}
		if fn, ok := env.CheckedExpressionType(e).(*typechecker.FunctionType); ok && env.ContainsBorrowStorage(fn.ReturnType) && !literalStringResult(body) {
			bc.reportBorrow(e, CodeBorrowEscape, "function literal cannot return borrowed storage")
		}
		bc.checkExpression(body, env)
	case *ast.BlockExpression:
		// A block in expression position (most importantly a function block
		// body): statements are checked under block scoping, so borrows
		// created inside are dropped when the block ends.
		if e.Block != nil {
			aside := bc.valueSetAside(e)
			if result := e.Result(); result != nil && aside {
				bc.setValueAside(result)
			}
			bc.checkBlock(e.Block, env, !aside)
		}
	default:
		// Other expressions don't create borrows
		// Note: Function bodies are Expressions, but they're handled in checkFunctionStatement
		// If the body contains nested statements (e.g., in let expressions), those would need
		// to be handled by the expression's own checking logic
	}
}

// extractConstantInt extracts a constant integer value from an expression
// Returns the value and true if it's a compile-time constant, or 0, false otherwise
func (bc *BorrowChecker) extractConstantInt(expr ast.Expression, ownerLength int64) (int64, bool) {
	if expr == nil {
		return 0, true // nil means default (0 for low, len for high)
	}

	if intLit, ok := expr.(*ast.IntegerLiteral); ok {
		val := intLit.Value
		// Handle negative indices: if val < 0, convert to len + val
		if val < 0 {
			if ownerLength < 0 {
				// Can't normalize negative index without knowing length
				return 0, false
			}
			val = ownerLength + val
		}
		return val, true
	}

	// Not a constant - can't prove disjointness
	return 0, false
}

// extractSliceRegion extracts region information from a slice expression
// Returns region and true if bounds are compile-time constants, or nil, false otherwise
func (bc *BorrowChecker) extractSliceRegion(slice *ast.SliceExpression, ownerLength int64) (*Region, bool) {
	// Extract low bound
	low, lowIsConst := bc.extractConstantInt(slice.Low, ownerLength)
	if !lowIsConst && slice.Low != nil {
		return nil, false
	}

	// Extract high bound
	high, highIsConst := bc.extractConstantInt(slice.High, ownerLength)
	if !highIsConst && slice.High != nil {
		return nil, false
	}

	// Handle defaults
	if slice.Low == nil {
		low = 0
	}
	if slice.High == nil {
		if ownerLength < 0 {
			return nil, false // Can't compute default high without length
		}
		high = ownerLength
	}

	// Validate bounds against the sequence whose indices these are.
	if low < 0 || high < low || ownerLength < 0 || high > ownerLength {
		return nil, false
	}

	return &Region{
		Offset: low,
		Length: high - low,
	}, true
}

// sliceOwner resolves an owned array at the actual slice occurrence. For
// an array field the containing record owns the storage and stays borrowed.
func (bc *BorrowChecker) sliceOwner(seq ast.Expression, env *typechecker.TypeEnvironment) (string, *typechecker.ArrayType) {
	array, ok := env.CheckedExpressionType(seq).(*typechecker.ArrayType)
	if !ok || array.IsSlice || array.IsSpan || array.Length < 0 {
		return "", nil
	}
	if name, ok := bufferPathOwner(seq); ok {
		if _, owner := bc.ownerStates[name]; owner {
			return name, array
		}
	}
	return "", nil
}

// checkSliceExpression checks slice operations for borrow creation
func (bc *BorrowChecker) checkSliceExpression(slice *ast.SliceExpression, env *typechecker.TypeEnvironment, targetVar string) {
	// A borrow named as the sequence of a bound slice is a derivation source,
	// not a direct use: deriving a disjoint sibling from a suspended parent is
	// legal, and createSubsliceWithRegion is the single authority for whether
	// the derivation is allowed. Every other sequence takes the normal use check.
	seqIdent, seqIsIdent := slice.Seq.(*ast.Identifier)
	var sourceInfo borrowInfo
	seqIsBorrow := false
	if seqIsIdent {
		sourceInfo, seqIsBorrow = bc.activeBorrows[seqIdent.Value]
	}
	if !seqIsBorrow || targetVar == "" {
		bc.checkExpression(slice.Seq, env)
	}

	// Check slice bounds expressions for any borrow-sensitive operations
	if slice.Low != nil {
		bc.checkExpression(slice.Low, env)
	}
	if slice.High != nil {
		bc.checkExpression(slice.High, env)
	}

	// According to the spec, slicing an owned array [N]T creates a View borrow
	// Slicing a View/[]T or Span/[*]T creates a derived subslice (no new borrow)

	if owner, array := bc.sliceOwner(slice.Seq, env); owner != "" {
		if targetVar != "" {
			region, _ := bc.extractSliceRegion(slice, array.Length)
			bc.createViewBorrowWithRegion(owner, targetVar, region, slice)
		}
		return
	}

	// Not an owner - check if it's a view/span being sliced (subslice)
	if seqIsIdent {
		ident := seqIdent
		if seqIsBorrow {
			if targetVar != "" {
				var newRegion *Region
				if sourceInfo.region != nil {
					if relative, ok := bc.extractSliceRegion(slice, sourceInfo.region.Length); ok {
						if absolute, ok := deriveRegion(sourceInfo.region, relative); ok {
							newRegion = absolute
						}
					}
				}
				bc.createSubsliceWithRegion(ident.Value, targetVar, newRegion, slice)
			}
			return
		}

		// Check type from environment to determine if this should be a borrow
		// Use type information to classify the identifier
		if scheme, ok := env.Get(ident.Value); ok {
			if arrType, ok := scheme.Type.(*typechecker.ArrayType); ok {
				if arrType.IsSlice {
					// This is a []T (view) - treat as existing borrow for subslice
					if targetVar != "" {
						// We need to find the owner - for now, treat as subslice of unknown source
						// In a full implementation, we'd track the source borrow
						bc.addError(ident, fmt.Sprintf("cannot create subslice '%s': source '%s' is a view but owner is unknown", borrowDisplayName(targetVar), ident.Value))
					}
					return
				} else if arrType.IsSpan {
					// This is a [*]T (span) - treat as existing borrow for subslice
					if targetVar != "" {
						bc.addError(ident, fmt.Sprintf("cannot create subslice '%s': source '%s' is a span but owner is unknown", borrowDisplayName(targetVar), ident.Value))
					}
					return
				}
			}
		}
	}
}

// extractOwnerName extracts the owner variable name from an expression
// Returns empty string if the expression is not an owned array reference
// This only returns non-empty for true owners (variables in ownerStates)
func (bc *BorrowChecker) extractOwnerName(expr ast.Expression) string {
	switch e := expr.(type) {
	case *ast.Identifier:
		// Only return non-empty if this is a true owner (has borrow state tracked)
		if _, exists := bc.ownerStates[e.Value]; exists {
			return e.Value
		}
		// Not an owner - could be a borrow or other variable
		return ""
	case *ast.PrefixExpression:
		// Handle *arr (pointer dereference) and &arr (address-of) for view()/span() calls
		if e.Operator == "*" || e.Operator == "&" {
			// &owner, or &record.field for a Buffer field: the borrow is of
			// the record binding that holds the buffer (section 2.8.6).
			if owner, isPath := bufferPathOwner(e.Right); isPath {
				if _, exists := bc.ownerStates[owner]; exists {
					return owner
				}
			}
		}
	}
	return ""
}

// elementFieldBase recognizes `&s[i].field` (and `&s[i].f.g`, any chain
// of fields below the element): the sequence binding s whose element's
// owned-array field the borrow names (docs/spec/50-borrowing.md section
// 8). Field hops above the element (`&r.items[i].f`) are not recognized:
// the storage there is the record r's, and `&r.items` names it.
func elementFieldBase(expr ast.Expression) (string, bool) {
	prefix, isPrefix := expr.(*ast.PrefixExpression)
	if !isPrefix || prefix.Operator != "&" {
		return "", false
	}
	path, isPath := prefix.Right.(*ast.IndexExpression)
	if !isPath || !path.Dot {
		return "", false
	}
	// Down the field chain to the element access.
	cur := path.Left
	for {
		next, isIndex := cur.(*ast.IndexExpression)
		if !isIndex {
			return "", false
		}
		if !next.Dot {
			base, isIdent := next.Left.(*ast.Identifier)
			if !isIdent {
				return "", false
			}
			return base.Value, true
		}
		cur = next.Left
	}
}

// checkElementFieldBorrow admits `view(&s[i].field)` / `span(&s[i].field)`:
// through an owned array of records s, the borrow is of s (the whole
// array, as `&record.field` borrows the record); through a span or view
// binding s, it is a reborrow of s — a derived borrow like `subslice`,
// so a writable field span from a read-only view is refused and two
// live writable reborrows of one span are checked for overlap (region
// unknown: they conflict). Reports whether the argument had this shape.
func (bc *BorrowChecker) checkElementFieldBorrow(call *ast.InvocationExpression, kind borrowKind, targetVar string) bool {
	source, ok := bc.elementFieldBorrowSource(call.Arguments[0])
	if !ok {
		return false
	}
	base := source.name
	if source.isOwner {
		if targetVar != "" {
			if kind == BorrowSpan {
				bc.createSpanBorrowWithRegion(base, targetVar, nil, call)
			} else {
				bc.createViewBorrowWithRegion(base, targetVar, nil, call)
			}
		} else if kind == BorrowSpan {
			tmp := "<inline span>"
			bc.createSpanBorrowWithRegion(base, tmp, nil, call)
			bc.dropBorrow(tmp)
			bc.recomputeOwnerStatesFromActiveBorrows()
		}
		return true
	}
	if kind == BorrowSpan && source.kind != BorrowSpan {
		bc.reportBorrow(call, CodeBorrowGeneric, fmt.Sprintf("span() of %s: %q is a read-only view; a writable field span needs a span", call.Arguments[0].String(), base))
		return true
	}
	if targetVar != "" {
		bc.createSubsliceWithRegion(base, targetVar, nil, call)
	}
	return true
}

// elementFieldBorrowSource resolves `&s[i].field`, the operand of view() or
// span(), to what the borrow is taken of (docs/spec/50-borrowing.md section
// 2): the owned array of records s, whole, or the span or view binding s,
// which the result reborrows and whose kind the source carries. It is the
// one answer for the call that binds such a borrow (checkElementFieldBorrow)
// and for an expression that only derives from one (sourceBorrows), so a
// slice of the view written in place has the owner the bound view has.
// Reports false for any other operand, and when s is neither.
func (bc *BorrowChecker) elementFieldBorrowSource(operand ast.Expression) (borrowSource, bool) {
	base, ok := elementFieldBase(operand)
	if !ok {
		return borrowSource{}, false
	}
	if _, isOwner := bc.ownerStates[base]; isOwner {
		return borrowSource{name: base, isOwner: true}, true
	}
	if info, tracked := bc.activeBorrows[base]; tracked {
		return borrowSource{name: base, kind: info.kind}, true
	}
	return borrowSource{}, false
}

// consumeBuffer moves a buffer owner out of the program's hands — a custody
// transition, a move into a record — or reports why it cannot: the owner
// was already moved or handed back, or a borrow of it is live. Through a
// record field (`submit(w.data)`) the owner is the record: the whole
// record is dead afterward, so the buffer keeps exactly one live name
// (docs/spec/92-ffi.md section 2.8.6).
func (bc *BorrowChecker) consumeBuffer(owner string, site ast.Node, action string) {
	if bc.consumedOwners[owner] != nil {
		bc.reportConsumed(site, owner,
			fmt.Sprintf("buffer %q was already moved or handed back", owner))
		return
	}
	for _, kind := range []borrowKind{BorrowSpan, BorrowView} {
		if borrowName, info, live := bc.firstActiveBorrow(owner, kind); live {
			d := bc.reportBorrow(site, CodeBorrowGeneric,
				fmt.Sprintf("buffer %q cannot %s while borrow %q is live", owner, action, borrowName))
			bc.addBorrowContext(d, borrowName, info, fmt.Sprintf("borrow %q still reads the buffer's memory", borrowName))
			d.AddHelp("let the view or span leave scope first")
			return
		}
	}
	bc.markConsumed(owner, site)
}

// bufferPathOwner names the binding a Buffer operand belongs to: the
// binding itself, or the record binding of a field path `w.data`
// (docs/spec/92-ffi.md section 2.8.6).
func bufferPathOwner(expr ast.Expression) (string, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value, true
	case *ast.IndexExpression:
		if e.Dot {
			if base, isIdent := e.Left.(*ast.Identifier); isIdent {
				return base.Value, true
			}
		}
	}
	return "", false
}

// checkIndexExpression checks index operations
func (bc *BorrowChecker) checkIndexExpression(index *ast.IndexExpression, env *typechecker.TypeEnvironment) {
	// Indexing doesn't create borrows, but we should check the expressions
	bc.checkExpression(index.Left, env)
	if index.Dot {
		bc.checkProjectedBorrowUse(index, env)
	} else {
		bc.checkExpression(index.Index, env)
	}
}

// A tracked field holds its own loan. A live writable child suspends use
// through that field just as it would suspend use through a named span.
func (bc *BorrowChecker) checkProjectedBorrowUse(index *ast.IndexExpression, env *typechecker.TypeEnvironment) {
	if len(bc.activeBorrows) == 0 {
		return
	}
	if path, ok := fieldPath(index); ok {
		if info, tracked := bc.activeBorrows[path]; tracked && len(info.reborrows) > 0 {
			bc.checkIdentifierUse(index, path, env, false)
		}
	}
}

// checkInvocationExpression checks function calls for borrow operations
func (bc *BorrowChecker) checkInvocationExpression(call *ast.InvocationExpression, env *typechecker.TypeEnvironment, targetVar string) {
	// A register constructor (docs/spec/96-aarch64-mmio.md section 2) makes
	// typed authority from an address the program vouches for. The type
	// checker admits it only inside an unsafe block; the contract is
	// recorded here, under its own code, so a module accepts it explicitly
	// (`admit OAK-B0123`).
	if spec, constructs := typechecker.MmioConstructionCall(call); constructs {
		bc.reportMachineRegisterAssumption(call, spec.Member, spec.Width.Carrier(), string(spec.Access))
	}
	// An Objective-C message send (docs/spec/92-ffi.md section 2.12) calls
	// the runtime under a signature the program asserts for the selector's
	// implementation: the same kind of contract c.fn_at records, under the
	// same code, so `admit OAK-B0122` accepts both and nothing else does.
	if signature, isSend := typechecker.MessageSendCallee(call.Function); isSend {
		d := bc.reportForeignFunctionAssumption(call,
			"message send contract assumed: the selector's implementation has the bracketed signature, with the receiver and selector as its two leading pointer parameters",
			"c.msg_send")
		d.AddNote("the assumption is the sender's, as for an extern prototype (docs/spec/92-ffi.md section 2.12); every argument passes exactly the declared boundary types, and the receiver and selector are opaque c.Ptr values")
		_ = signature
	}
	// A borrow named as the first argument of a bound derive builtin is a
	// derivation source, not a direct use; createSubsliceWithRegion is the
	// single authority for whether the derivation is allowed.
	// view(s) derives a read-only loan from the named span. Its argument
	// supplies the borrow provenance rather than another argument loan.
	namedView := ast.ViewedSpan(call) != nil
	skipDerivationSource := false
	// The builtin the checker bound the call to, or "": a declaration of
	// the program under a builtin's name is no borrow builtin (callee.go).
	builtin, _ := builtinCallee(call)
	if targetVar != "" && len(call.Arguments) > 0 {
		switch builtin {
		case "subslice", "view_as", "span_as":
			if firstIdent, ok := call.Arguments[0].(*ast.Identifier); ok {
				_, skipDerivationSource = bc.activeBorrows[firstIdent.Value]
			}
		case "view", "span":
			// &owner in a borrow-creation position is not a direct use of the
			// owner; createViewBorrowWithRegion/createSpanBorrowWithRegion is
			// the single authority for whether the borrow is allowed.
			skipDerivationSource = namedView || bc.extractOwnerName(call.Arguments[0]) != ""
		}
	}

	// 1. Check arguments FIRST under the pre-call state
	// This ensures that argument validation happens before any borrow state changes
	//
	// A string view conversion written directly as an argument
	// (`f(str_bytes("x"))`, `f(str_bytes(name))`) is a temporary with the
	// call's extent (F9): it borrows its literal or tracked string source
	// like a named view would, is dropped when the call returns, and never
	// outlives the callee, which cannot return a view (OAK-B0109).
	var temporaries []string
	defer func() {
		for _, name := range temporaries {
			bc.dropBorrow(name)
		}
		if len(temporaries) > 0 {
			bc.recomputeOwnerStatesFromActiveBorrows()
		}
	}()
	// Check effects while argument temporaries and any retained result
	// borrow are live, before the cleanup above releases temporaries.
	defer bc.checkCallGlobalAccesses(call, env)
	// A region result takes over its argument's loan after every argument
	// has been evaluated. Keep the argument live until that transfer.
	var retainedRegionArg ast.Expression
	var retainedTemp string
	if targetVar != "" {
		_, retainedRegionArg, _, _ = bc.regionCallResult(call, env)
	}
	// Check computed callee expressions (such as `(flag ? run | other)(...)`),
	// while leaving direct identifiers and dotted method/library accesses to
	// the call dispatch below.
	if call.Function != nil {
		switch fnExpr := call.Function.(type) {
		case *ast.Identifier:
		case *ast.IndexExpression:
			if !fnExpr.Dot {
				bc.checkExpression(fnExpr, env)
			}
		default:
			bc.checkExpression(fnExpr, env)
		}
	}
	ordinaryCall := !namedView
	// A builtin that derives or observes a descriptor checks its source
	// itself. An ordinary callee receives the loan.
	switch builtin {
	case "subslice", "view_as", "span_as", "len", "str_bytes", "str_from_utf8":
		ordinaryCall = false
	}
	var namedSpans []string
	ffiMutOperands := make(map[string]bool)
	ffiReadOperands := make(map[string]bool)
	noteFFIOperand := func(node ast.Node, name string, mutable bool) {
		if mutable {
			if ffiMutOperands[name] || ffiReadOperands[name] {
				bc.reportBorrow(node, CodeReborrowOverlap, fmt.Sprintf("writable operand %q is passed to more than one parameter of the same foreign call", name))
			}
			ffiMutOperands[name] = true
			if info, tracked := bc.activeBorrows[name]; tracked && info.kind == BorrowSpan {
				namedSpans = append(namedSpans, name)
			}
		} else {
			if ffiMutOperands[name] {
				bc.reportBorrow(node, CodeReborrowOverlap, fmt.Sprintf("operand %q is passed both as writable and readable to the same foreign call", name))
			}
			ffiReadOperands[name] = true
		}
	}
	for i, arg := range call.Arguments {
		if inner, ok := arg.(*ast.InvocationExpression); ok && isStringViewConversion(inner) {
			name := argumentLoan(call, i)
			bc.checkStringViewCall(inner, env, name)
			temporaries = append(temporaries, name)
			continue
		}
		// A boundary span (docs/spec/92-ffi.md section 2.5.2) is a read use
		// of the view's owner, or a write use of the span's owner, for the
		// extent of the foreign call — the rule an Oak callee taking []T or
		// [*]T already gets. The pointer never outlives the call: the form
		// has no type and the typechecker admits it in no other position.
		if operand, mutable, isSpan := boundarySpanOperand(arg, env); isSpan {
			bc.checkIdentifierUse(operand, operand.Value, env, mutable)
			noteFFIOperand(operand, operand.Value, mutable)
			continue
		}
		// A C string from Oak bytes (docs/spec/92-ffi.md section 2.5.3) is a
		// read use of the view's owner for the extent of the foreign call;
		// a literal operand borrows nothing.
		if operand, isLiteral, isCString := cStringOperand(arg, env); isCString {
			if !isLiteral {
				bc.checkIdentifierUse(operand, operand.Value, env, false)
				noteFFIOperand(operand, operand.Value, false)
			}
			continue
		}
		// An argument vector (docs/spec/92-ffi.md section 2.5.6) reads the
		// strings' owner and writes the slots' owner for the extent of the
		// foreign call; an out-parameter (section 2.5.7) writes its local.
		if bytes, slots, isArgv := argvOperands(arg, env); isArgv {
			bc.checkIdentifierUse(bytes, bytes.Value, env, false)
			noteFFIOperand(bytes, bytes.Value, false)
			bc.checkIdentifierUse(slots, slots.Value, env, true)
			noteFFIOperand(slots, slots.Value, true)
			continue
		}
		if operand, isOut := outOperand(arg, env); isOut {
			bc.checkIdentifierUse(operand, operand.Value, env, true)
			noteFFIOperand(operand, operand.Value, true)
			continue
		}
		// A borrow-carrying record may be passed to a parameter that
		// declares its region (docs/spec/50-borrowing.md section 8c) when
		// the argument's borrows are tracked; otherwise aggregates fail
		// closed.
		regionAccepted := false
		if bc.regionParameterAccepts(call, i, env) {
			if sources, traced := bc.sourceBorrows(arg, env); traced {
				regionAccepted = true
				if !isDirectBorrowType(env.CheckedExpressionType(arg)) {
					for _, source := range sources {
						if !source.isOwner && source.kind == BorrowSpan {
							namedSpans = append(namedSpans, source.name)
						}
					}
				}
			}
		}
		if !regionAccepted {
			bc.checkAggregateStorage(arg, env, false)
		}
		array, borrowed := env.CheckedExpressionType(arg).(*typechecker.ArrayType)
		if ordinaryCall && borrowed && (array.IsSlice || array.IsSpan) {
			// A named descriptor already holds a live loan. A nested call
			// may use it to finish evaluating a scalar argument before the
			// outer callee receives any of its parameters.
			if path, ok := fieldPath(arg); ok {
				if _, tracked := bc.activeBorrows[path]; tracked {
					bc.checkExpression(arg, env)
					if array.IsSpan {
						namedSpans = append(namedSpans, path)
					}
					continue
				}
			}
			name := argumentLoan(call, i)
			before := len(bc.recorded())
			bc.checkExpression(arg, env, name)
			temporaries = append(temporaries, name)
			if !bc.hasErrorSince(before) {
				bc.completeDirectBorrow(arg, name, array, arg, env)
			}
			if arg == retainedRegionArg {
				retainedTemp = name
			}
			continue
		}
		if i == 0 && skipDerivationSource {
			continue
		}
		bc.checkExpression(arg, env)
	}

	// Every named span must still be available at entry to the callee.
	// Distinct live spans already passed sibling/owner admission when
	// created. Passing the same binding twice would bypass that admission.
	seen := make(map[string]bool)
	for _, path := range namedSpans {
		if seen[path] {
			bc.reportBorrow(call, CodeReborrowOverlap, fmt.Sprintf("writable span %q is passed to more than one parameter of the same call", path))
			continue
		}
		seen[path] = true
		if info := bc.activeBorrows[path]; len(info.reborrows) != 0 {
			bc.checkIdentifierUse(call, path, env, false)
		}
	}

	// The arguments are checked and their loans are live: note whether one
	// of them borrows this frame (borrowchecker/frame_borrow.go).
	bc.recordFrameBorrow(call, env)

	// An inbound buffer borrow (docs/spec/92-ffi.md section 2.7): the
	// binding borrows a foreign owner that lives exactly as long as the
	// enclosing block, so the view or span is dropped at the block's end
	// and cannot escape it, and the assumption the program makes about the
	// runtime's memory is recorded where every other unsafe assumption is.
	// A foreign function pointer (docs/spec/92-ffi.md section 2.10): the
	// binding names a function at an address the program vouches for;
	// the contract is recorded like the foreign-buffer one, under its own
	// code, so a module accepts it explicitly (`admit OAK-B0122`).
	if typechecker.ForeignFunctionAtCall(call) && targetVar != "" {
		d := bc.reportForeignFunctionAssumption(call,
			fmt.Sprintf("foreign function contract assumed for %q: the pointer is a function of the annotated signature, callable until the block ends", targetVar),
			targetVar)
		d.AddNote("the assumption is the binding author's, as for an extern prototype (docs/spec/92-ffi.md section 2.10); a NULL pointer traps at c.fn_at, and every call passes exactly the annotated argument types")
		return
	}
	// The form is the one the type checker marked as the library's
	// (ast.CallLibrary): a call through an element of a field named
	// `borrow`, under a binding named `c`, is written the same way and
	// borrows nothing foreign.
	if member, _, isForeign := typechecker.ForeignBorrowCall(call); isForeign && call.CheckedBinding == ast.CallLibrary && targetVar != "" {
		if member == "own" {
			// An owned foreign buffer (docs/spec/92-ffi.md section 2.8):
			// the binding is an owner, registered by its declaration; the
			// contract lasts until c.disown hands the memory back.
			d := bc.reportUnsafeAssumption(call,
				fmt.Sprintf("foreign buffer contract assumed for owner %q: the pointer addresses the given count of elements, valid and unaliased until c.disown(%s)", targetVar, targetVar),
				targetVar, nil, "", nil)
			d.AddNote("the assumption is the binding author's, as for an extern prototype (docs/spec/92-ffi.md section 2.8); indexing through its views and spans stays bounds-checked against the count")
			return
		}
		owner := "$foreign:" + targetVar
		if member == "borrow" || member == "borrow_string" {
			bc.createViewBorrowWithRegion(owner, targetVar, nil, call)
		} else {
			bc.createSpanBorrowWithRegion(owner, targetVar, nil, call)
		}
		contract := fmt.Sprintf("foreign buffer contract assumed for %q: the pointer addresses the given count of elements, valid and unaliased for writes until the block ends", targetVar)
		if member == "borrow_string" {
			// An inbound C string (docs/spec/92-ffi.md section 2.7.1): the
			// count is the terminator's offset, read at runtime.
			contract = fmt.Sprintf("foreign buffer contract assumed for %q: the pointer addresses a NUL-terminated string that stays valid and unwritten until the block ends", targetVar)
		}
		d := bc.reportUnsafeAssumption(call, contract, targetVar, nil, "", nil)
		d.AddNote("the assumption is the binding author's, as for an extern prototype (docs/spec/92-ffi.md section 2.7); indexing stays bounds-checked against the count")
		return
	}
	// c.disown(b) hands a buffer's memory back (docs/spec/92-ffi.md section
	// 2.8): rejected while any view or span of it is live, and the binding
	// is consumed afterward.
	if owner, isDisown := foreignDisownOperand(call); isDisown {
		if bc.consumedOwners[owner] != nil {
			bc.reportConsumed(call, owner,
				fmt.Sprintf("buffer %q was already handed back by c.disown", owner))
			return
		}
		for _, kind := range []borrowKind{BorrowSpan, BorrowView} {
			if borrowName, info, live := bc.firstActiveBorrow(owner, kind); live {
				d := bc.reportBorrow(call, CodeBorrowGeneric,
					fmt.Sprintf("buffer %q cannot be handed back while borrow %q is live", owner, borrowName))
				bc.addBorrowContext(d, borrowName, info, fmt.Sprintf("borrow %q still reads the buffer's memory", borrowName))
				d.AddHelp("let the view or span leave scope before c.disown")
				return
			}
		}
		bc.markConsumed(owner, call)
		return
	}
	// A custody transition (docs/spec/92-ffi.md section 2.8.5) moves the
	// buffer: rejected while any borrow of it is live, and the old binding
	// is consumed; the result is the same resource under its new name.
	if owner, isTransition := custodyTransitionOperand(call, env); isTransition {
		bc.consumeBuffer(owner, call, "change custody")
		return
	}
	// 2. Then apply borrow-sensitive builtins
	// Arguments are already validated, so we can safely create borrows
	if ident, ok := call.Function.(*ast.Identifier); ok {
		switch builtin {
		case "str_from_utf8", "str_bytes":
			bc.checkStringViewCall(call, env, targetVar)
		case "view":
			bc.checkViewCall(call, env, targetVar)
		case "span":
			bc.checkSpanCall(call, env, targetVar)
		case "subslice":
			bc.checkSubsliceCall(call, env, targetVar)
		case "view_as":
			bc.checkViewAsCall(call, env, targetVar)
		case "span_as":
			bc.checkSpanAsCall(call, env, targetVar)
		}
		// The table holds functions of the package: a function declared
		// inside a body under the name of one is not it.
		if targetVar != "" && bc.staticStringFunctions[ident.Value] && bc.localFunction(ident.Value) == nil && bc.isDirectDeclaredCallName(call) == ident.Value {
			bc.createViewBorrowWithRegion("$literal-call:"+targetVar, targetVar, nil, call)
		}
		// A region-indexed function (docs/spec/50-borrowing.md section 8c):
		// the binding reborrows the argument in the region position.
		if targetVar != "" {
			if retainedTemp != "" {
				bc.dropBorrow(retainedTemp)
				bc.recomputeOwnerStatesFromActiveBorrows()
			}
			bc.bindRegionCall(call, targetVar, env)
		}
	}

	// For other non-builtin functions, the arg walk above is all we need.
}

// boundarySpanOperand recognizes `c.span_of(v)` / `c.span_mut_of(s)` in
// argument position (docs/spec/92-ffi.md section 2.5): the named operand and
// whether the foreign callee may write through it. A local binding named `c`
// shadows the library, as for every library call.
func boundarySpanOperand(arg ast.Expression, env *typechecker.TypeEnvironment) (operand *ast.Identifier, mutable, ok bool) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return nil, false, false
	}
	member, isLibrary := cLibraryMember(call, env)
	if !isLibrary || (member != "span_of" && member != "span_mut_of") {
		return nil, false, false
	}
	operand, isIdent := call.Arguments[0].(*ast.Identifier)
	if !isIdent {
		return nil, false, false
	}
	return operand, member == "span_mut_of", true
}

// cStringOperand recognizes `c.cstr(v)` in argument position
// (docs/spec/92-ffi.md section 2.5.3): the named view operand, or a literal
// (isLiteral) that borrows nothing. A local binding named `c` shadows the
// library, as for every other library call.
func cStringOperand(arg ast.Expression, env *typechecker.TypeEnvironment) (operand *ast.Identifier, isLiteral, ok bool) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return nil, false, false
	}
	if member, isLibrary := cLibraryMember(call, env); !isLibrary || member != "cstr" {
		return nil, false, false
	}
	if _, literal := call.Arguments[0].(*ast.StringLiteral); literal {
		return nil, true, true
	}
	operand, isIdent := call.Arguments[0].(*ast.Identifier)
	if !isIdent {
		return nil, false, false
	}
	return operand, false, true
}

// cLibraryMemberCall recognizes `c.<member>(...)` in argument position when
// no local binding named `c` shadows the library, returning the call.
func cLibraryMemberCall(arg ast.Expression, member string, arity int, env *typechecker.TypeEnvironment) (*ast.InvocationExpression, bool) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != arity {
		return nil, false
	}
	if name, isLibrary := cLibraryMember(call, env); !isLibrary || name != member {
		return nil, false
	}
	return call, true
}

// argvOperands recognizes `c.argv_of(bytes, slots)` in argument position
// (docs/spec/92-ffi.md section 2.5.6): the named view and span operands.
func argvOperands(arg ast.Expression, env *typechecker.TypeEnvironment) (bytes, slots *ast.Identifier, ok bool) {
	call, isArgv := cLibraryMemberCall(arg, "argv_of", 2, env)
	if !isArgv {
		return nil, nil, false
	}
	bytes, bytesIsIdent := call.Arguments[0].(*ast.Identifier)
	slots, slotsIsIdent := call.Arguments[1].(*ast.Identifier)
	if !bytesIsIdent || !slotsIsIdent {
		return nil, nil, false
	}
	return bytes, slots, true
}

// outOperand recognizes `c.out(x)` in argument position (docs/spec/92-ffi.md
// section 2.5.7): the named local the foreign callee writes.
func outOperand(arg ast.Expression, env *typechecker.TypeEnvironment) (operand *ast.Identifier, ok bool) {
	call, isOut := cLibraryMemberCall(arg, "out", 1, env)
	if !isOut {
		return nil, false
	}
	operand, isIdent := call.Arguments[0].(*ast.Identifier)
	if !isIdent {
		return nil, false
	}
	return operand, true
}

// checkViewCall handles view() calls: creates a read-only borrow
func (bc *BorrowChecker) checkViewCall(call *ast.InvocationExpression, env *typechecker.TypeEnvironment, targetVar string) {
	if len(call.Arguments) != 1 {
		bc.addError(call, "view() expects exactly one argument")
		return
	}

	if source := ast.ViewedSpan(call); source != nil {
		info, tracked := bc.activeBorrows[source.Value]
		if !tracked || info.kind != BorrowSpan {
			bc.reportBorrow(call, CodeBorrowGeneric, "view needs a tracked span")
		} else if targetVar != "" {
			bc.createDerivedBorrow(source.Value, targetVar, info.region, call, BorrowView)
		}
		return
	}

	// The argument should be a pointer to an owned array: *[N]T
	// Note: extractOwnerName only handles direct &owner or *owner patterns
	ownerName := bc.extractOwnerName(call.Arguments[0])
	if ownerName == "" {
		if bc.checkElementFieldBorrow(call, BorrowView, targetVar) {
			return
		}
		bc.reportBorrow(call, CodeBorrowGeneric, fmt.Sprintf("view() argument %s must be &owner of an owned array, &record.field naming an owned-array field, or &s[i].field through a span, view, or array of records", call.Arguments[0].String()))
		return
	}

	if targetVar != "" {
		region := borrowOperandRegion(call.Arguments[0], env)
		bc.createViewBorrowWithRegion(ownerName, targetVar, region, call)
	}
}

// Resolve the length at this occurrence, including local bindings and array fields.
func borrowOperandRegion(operand ast.Expression, env *typechecker.TypeEnvironment) *Region {
	if address, ok := operand.(*ast.PrefixExpression); ok && address.Operator == "&" {
		if array, ok := env.CheckedExpressionType(address.Right).(*typechecker.ArrayType); ok && !array.IsSlice && !array.IsSpan && array.Length >= 0 {
			return &Region{Length: array.Length}
		}
	}
	return nil
}

// checkSpanCall handles span() calls: creates a unique writable borrow
func (bc *BorrowChecker) checkSpanCall(call *ast.InvocationExpression, env *typechecker.TypeEnvironment, targetVar string) {
	if len(call.Arguments) != 1 {
		bc.addError(call, "span() expects exactly one argument")
		return
	}

	// The argument should be a pointer to an owned array: *[N]T
	// Note: extractOwnerName only handles direct &owner or *owner patterns
	ownerName := bc.extractOwnerName(call.Arguments[0])
	if ownerName == "" {
		if bc.checkElementFieldBorrow(call, BorrowSpan, targetVar) {
			return
		}
		bc.reportBorrow(call, CodeBorrowGeneric, fmt.Sprintf("span() argument %s must be &owner of an owned array, &record.field naming an owned-array field, or &s[i].field through a span or array of records", call.Arguments[0].String()))
		return
	}

	if targetVar != "" {
		region := borrowOperandRegion(call.Arguments[0], env)
		bc.createSpanBorrowWithRegion(ownerName, targetVar, region, call)
	} else {
		// An anonymous inline span (e.g. `span(&owner)[i] = v`) must still
		// obey write exclusivity against any active borrows on ownerName.
		tmp := "<inline span>"
		region := borrowOperandRegion(call.Arguments[0], env)
		bc.createSpanBorrowWithRegion(ownerName, tmp, region, call)
		bc.dropBorrow(tmp)
		bc.recomputeOwnerStatesFromActiveBorrows()
	}
}

// checkSubsliceCall handles subslice() calls: creates a derived borrow
func (bc *BorrowChecker) checkSubsliceCall(call *ast.InvocationExpression, env *typechecker.TypeEnvironment, targetVar string) {
	if len(call.Arguments) != 3 {
		bc.addError(call, "subslice() expects exactly three arguments (view/span, start, len)")
		return
	}

	// The source is a view/span binding, or a borrow field of a record
	// binding (cursor.data — docs/spec/50-borrowing.md sections 8b, 8c).
	sourceName, ok := fieldPath(call.Arguments[0])
	if !ok {
		// A source written in place (`subslice(view(&owner), a, n)`) names
		// no binding to derive from. It was walked as an operand of this
		// call; what the result borrows is the source's owners
		// (OwnerOf(subslice(v)) = OwnerOf(v), section 2), which the binding
		// or argument that receives it completes as for a bracket slice of
		// the same expression, and refuses when it cannot establish them
		// (completeDirectBorrow).
		return
	}
	if targetVar == "" {
		return
	}
	sourceInfo, exists := bc.activeBorrows[sourceName]
	if !exists {
		bc.createSubsliceWithRegion(sourceName, targetVar, nil, call)
		return
	}

	var region *Region
	if sourceInfo.region != nil {
		start, startOK := call.Arguments[1].(*ast.IntegerLiteral)
		length, lengthOK := call.Arguments[2].(*ast.IntegerLiteral)
		if startOK && lengthOK && start.Value >= 0 && length.Value >= 0 {
			relative := &Region{Offset: start.Value, Length: length.Value}
			if absolute, ok := deriveRegion(sourceInfo.region, relative); ok {
				region = absolute
			}
		}
	}
	bc.createSubsliceWithRegion(sourceName, targetVar, region, call)
}

// checkViewAsCall handles view_as() calls: creates a derived view borrow with different element type
func (bc *BorrowChecker) checkViewAsCall(call *ast.InvocationExpression, env *typechecker.TypeEnvironment, targetVar string) {
	if len(call.Arguments) != 1 {
		bc.addError(call, "view_as() expects exactly one argument")
		return
	}

	// view_as[U](view(&owner)): the scalar view borrows the owner whole,
	// exactly as view(&owner) does (docs/spec/50-borrowing.md section 8d).
	if inner, isCall := call.Arguments[0].(*ast.InvocationExpression); isCall {
		if builtinCall(inner, "view") && len(inner.Arguments) == 1 {
			bc.checkViewCall(inner, env, targetVar)
			return
		}
	}
	// The argument should be an existing view ([]T)
	// view_as reinterprets the view but doesn't create a new borrow from the owner
	if ident, ok := call.Arguments[0].(*ast.Identifier); ok {
		// Check if this is an existing borrow
		if sourceInfo, exists := bc.activeBorrows[ident.Value]; exists {
			if sourceInfo.kind == BorrowView {
				// This is a view - create a derived view borrow (like subslice)
				if targetVar != "" {
					bc.createSubsliceWithRegion(ident.Value, targetVar, nil, call)
				}
			} else {
				bc.addError(ident, "view_as() argument must be a view ([]T), got span ([*]T)")
			}
		} else {
			// Check type from environment
			if scheme, ok := env.Get(ident.Value); ok {
				if arrType, ok := scheme.Type.(*typechecker.ArrayType); ok {
					if arrType.IsSlice {
						// This is a []T but not tracked - might be from outer scope
						// For now, we'll allow it but can't track the owner
						bc.addError(ident, fmt.Sprintf("view_as() argument '%s' is a view but owner is unknown (may be from outer scope)", ident.Value))
					} else {
						bc.addError(ident, "view_as() argument must be a view ([]T)")
					}
				}
			}
		}
	} else {
		bc.addError(call.Arguments[0], "view_as() argument must be a view variable")
	}
}

// checkSpanAsCall handles span_as() calls: creates a derived span borrow with different element type
func (bc *BorrowChecker) checkSpanAsCall(call *ast.InvocationExpression, env *typechecker.TypeEnvironment, targetVar string) {
	if len(call.Arguments) != 1 {
		bc.addError(call, "span_as() expects exactly one argument")
		return
	}

	// span_as[U](span(&owner)) transfers the inline whole-owner loan to
	// the result. Scalar offsets use a different unit from record offsets.
	if inner, ok := call.Arguments[0].(*ast.InvocationExpression); ok {
		if builtinCall(inner, "span") && len(inner.Arguments) == 1 {
			bc.checkSpanCall(inner, env, targetVar)
			if loan, tracked := bc.activeBorrows[targetVar]; tracked {
				loan.region = nil
				bc.activeBorrows[targetVar] = loan
			}
			return
		}
	}
	// The argument should be an existing span ([*]T)
	// span_as reinterprets the span but doesn't create a new borrow from the owner
	if ident, ok := call.Arguments[0].(*ast.Identifier); ok {
		// Check if this is an existing borrow
		if sourceInfo, exists := bc.activeBorrows[ident.Value]; exists {
			if sourceInfo.kind == BorrowSpan {
				// This is a span - create a derived span borrow (like subslice)
				if targetVar != "" {
					bc.createSubsliceWithRegion(ident.Value, targetVar, nil, call)
				}
			} else {
				bc.addError(ident, "span_as() argument must be a span ([*]T), got view ([]T)")
			}
		} else {
			// Check type from environment
			if scheme, ok := env.Get(ident.Value); ok {
				if arrType, ok := scheme.Type.(*typechecker.ArrayType); ok {
					if arrType.IsSpan {
						// This is a [*]T but not tracked - might be from outer scope
						bc.addError(ident, fmt.Sprintf("span_as() argument '%s' is a span but owner is unknown (may be from outer scope)", ident.Value))
					} else {
						bc.addError(ident, "span_as() argument must be a span ([*]T)")
					}
				}
			}
		}
	} else {
		bc.addError(call.Arguments[0], "span_as() argument must be a span variable")
	}
}

// checkIdentifierUse checks if an identifier is being used while its owner is borrowed
// This enforces that owners cannot be used directly while they have active borrows
// isWrite indicates if this is a write operation (assignment target)
func (bc *BorrowChecker) checkIdentifierUse(node ast.Node, name string, env *typechecker.TypeEnvironment, isWrite bool) {
	if bc.consumedOwners[name] != nil {
		d := bc.reportConsumed(node, name,
			fmt.Sprintf("%q cannot be used after its buffer was handed back or moved", name))
		d.AddHelp("create a new buffer with c.own, or move the use before c.disown, the transition, or the record literal")
		return
	}
	if info, isBorrow := bc.activeBorrows[name]; isBorrow && len(info.reborrows) > 0 {
		title := fmt.Sprintf("writable span %q is suspended by reborrow %q", name, bc.reborrowDisplayName(info.reborrows[0]))
		if len(info.reborrows) > 1 {
			title = fmt.Sprintf("writable span %q is suspended by %d live reborrows", name, len(info.reborrows))
		}
		d := bc.reportBorrow(node, CodeBorrowSuspended, title)
		for _, childName := range info.reborrows {
			if child, ok := bc.activeBorrows[childName]; ok {
				childName = bc.reborrowDisplayName(childName)
				bc.addBorrowContext(d, childName, child,
					fmt.Sprintf("reborrow %q temporarily holds part of this writable authority", childName))
			}
		}
		d.AddHelp("use the child spans, or let them leave scope before using the parent span again")
		return
	}

	// Check if this is an owner
	state, isOwner := bc.ownerStates[name]
	if !isOwner {
		// Not an owner - could be a borrow or other variable, no restriction
		return
	}

	// This is an owner - check if it's being used while borrowed.
	if state == UniqueWrite {
		d := bc.reportBorrow(node, CodeOwnerUsedDuringSpan,
			fmt.Sprintf("owner %q cannot be used while writable access is active", name))
		if borrowName, info, ok := bc.firstActiveBorrow(name, BorrowSpan); ok {
			bc.addBorrowContext(d, borrowName, info,
				fmt.Sprintf("writable span %q keeps exclusive access here", borrowName))
		}
		d.AddHelp("use the existing span for access, or let it leave scope before using the owner directly")
		return
	}

	if state == SharedRead && isWrite {
		d := bc.reportBorrow(node, CodeOwnerWrittenDuringView,
			fmt.Sprintf("owner %q cannot be written while read-only views are active", name))
		if borrowName, info, ok := bc.firstActiveBorrow(name, BorrowView); ok {
			bc.addBorrowContext(d, borrowName, info,
				fmt.Sprintf("read-only view %q observes this owner", borrowName))
		}
		d.AddHelp("finish using the views before mutating the owner")
		return
	}

	// SharedRead + read operation: allowed (multiple readers can coexist).
}

// The owner-state decision procedures below are maintained as line-for-line
// transliterations of spec/lean/Oak/BorrowStateRefinement.lean, which proves
// them sound and complete against the abstract ownership transitions of
// Oak.Borrowing (view admission ↔ acquireRead, span-core admission ↔
// acquireWrite, recompute ↔ release targets).

// admitViewBorrow: a read-only view is admitted unless a writer holds the
// owner (Oak.BorrowStateRefinement.admitView).
func admitViewBorrow(state BorrowState) bool {
	return state != UniqueWrite
}

// admitSpanBorrowCore: the single-writer core admits a writable span only
// from the free state (Oak.BorrowStateRefinement.admitSpanCore). The
// disjoint multi-span and unsafe-admission extensions layer on top and are
// refined separately (Oak.ReborrowRefinement, Oak.Unsafe).
func admitSpanBorrowCore(state BorrowState) bool {
	return state == Free
}

// ownerStateFor recomputes an owner's state from its remaining live borrows
// (Oak.BorrowStateRefinement.ownerStateFor). Both kinds live at once is the
// flagged impossible case.
func ownerStateFor(hasViews, hasSpans bool) (BorrowState, bool) {
	switch {
	case hasViews && hasSpans:
		return Free, false
	case hasSpans:
		return UniqueWrite, true
	case hasViews:
		return SharedRead, true
	default:
		return Free, true
	}
}

// createViewBorrow creates a read-only borrow (view) from an owner
func (bc *BorrowChecker) createViewBorrow(ownerName, borrowName string) {
	bc.createViewBorrowWithRegion(ownerName, borrowName, nil, nil)
}

// createViewBorrowWithRegion creates a read-only borrow (view) from an owner with region information.
func (bc *BorrowChecker) createViewBorrowWithRegion(ownerName, borrowName string, region *Region, origin ast.Node) {
	if bc.consumedOwners[ownerName] != nil {
		bc.reportConsumed(origin, ownerName,
			fmt.Sprintf("buffer %q cannot be borrowed after it was moved or handed back", ownerName))
		return
	}
	state := bc.ownerStates[ownerName]
	if !admitViewBorrow(state) {
		d := bc.reportBorrow(origin, CodeViewConflictsWithSpan,
			fmt.Sprintf("view %q cannot be created while %q has writable access", borrowDisplayName(borrowName), ownerName))
		if existingName, info, ok := bc.firstActiveBorrow(ownerName, BorrowSpan); ok {
			bc.addBorrowContext(d, existingName, info,
				fmt.Sprintf("writable span %q already has exclusive access", existingName))
		}
		d.AddHelp("end the writable span before creating a read-only view")
		return
	}

	// Transition to SharedRead if not already.
	bc.ownerStates[ownerName] = SharedRead

	// Track this borrow with metadata.
	bc.activeBorrows[borrowName] = borrowInfo{
		owner:      ownerName,
		kind:       BorrowView,
		blockDepth: bc.currentBlockDepth,
		region:     region,
		origin:     origin,
	}
}

// createSpanBorrow creates a unique writable borrow (span) from an owner
func (bc *BorrowChecker) createSpanBorrow(ownerName, borrowName string) {
	bc.createSpanBorrowWithRegion(ownerName, borrowName, nil, nil)
}

// createSpanBorrowWithRegion creates a unique writable borrow (span) from an owner with region information.
// Multiple spans are allowed only when every active writable region is provably disjoint.
func (bc *BorrowChecker) createSpanBorrowWithRegion(ownerName, borrowName string, region *Region, origin ast.Node) {
	if bc.consumedOwners[ownerName] != nil {
		bc.reportConsumed(origin, ownerName,
			fmt.Sprintf("buffer %q cannot be borrowed after it was moved or handed back", ownerName))
		return
	}
	state := bc.ownerStates[ownerName]
	spanNames := bc.activeBorrowNames(ownerName, BorrowSpan)

	if len(spanNames) > 0 {
		var conflictName string
		var conflict borrowInfo
		allDisjoint := region != nil
		if allDisjoint {
			for _, existingName := range spanNames {
				existing := bc.activeBorrows[existingName]
				if existing.region == nil || regionsOverlap(region, existing.region) {
					allDisjoint = false
					conflictName = existingName
					conflict = existing
					break
				}
			}
		} else {
			conflictName = spanNames[0]
			conflict = bc.activeBorrows[conflictName]
		}
		conflictName = borrowDisplayName(conflictName)

		if allDisjoint || bc.unsafeDepth > 0 {
			if !allDisjoint {
				// Oak.Unsafe: inside an unsafe boundary the unprovable
				// writable-disjointness obligation is admitted, not proven.
				var existingRegion *Region
				if conflict.owner != "" {
					existingRegion = conflict.region
				}
				d := bc.reportUnsafeAssumption(origin,
					fmt.Sprintf("unsafe assumption: writable span %q is assumed disjoint from existing writable access to %q", borrowDisplayName(borrowName), ownerName),
					borrowDisplayName(borrowName), region, conflictName, existingRegion)
				d.AddNote(fmt.Sprintf("requested region: %s", describeRegion(region)))
				if conflictName != "" {
					bc.addBorrowContext(d, conflictName, conflict,
						fmt.Sprintf("existing span %q covers %s", conflictName, describeRegion(conflict.region)))
				}
				d.AddNote("Oak cannot prove the writable regions are disjoint; this unsafe block takes responsibility for that fact")
			}
			bc.activeBorrows[borrowName] = borrowInfo{
				owner:      ownerName,
				kind:       BorrowSpan,
				blockDepth: bc.currentBlockDepth,
				region:     region,
				origin:     origin,
			}
			return
		}

		d := bc.reportBorrow(origin, CodeSpanOverlap,
			fmt.Sprintf("writable span %q may overlap existing writable access to %q", borrowDisplayName(borrowName), ownerName))
		d.AddNote(fmt.Sprintf("requested region: %s", describeRegion(region)))
		if conflictName != "" {
			bc.addBorrowContext(d, conflictName, conflict,
				fmt.Sprintf("existing span %q covers %s", conflictName, describeRegion(conflict.region)))
		}
		if region == nil || (conflictName != "" && conflict.region == nil) {
			d.AddNote("Oak could not prove the writable regions are disjoint, so it rejects the alias conservatively")
		}
		d.AddHelp("split the owner into statically disjoint regions before taking multiple writable spans")
		return
	}

	if state == SharedRead {
		d := bc.reportBorrow(origin, CodeSpanConflictsWithView,
			fmt.Sprintf("writable span %q cannot be created while %q has read-only views", borrowDisplayName(borrowName), ownerName))
		if existingName, info, ok := bc.firstActiveBorrow(ownerName, BorrowView); ok {
			bc.addBorrowContext(d, existingName, info,
				fmt.Sprintf("read-only view %q is still active", existingName))
		}
		d.AddHelp("finish using the views before requesting writable access")
		return
	}

	if admitSpanBorrowCore(state) {
		bc.ownerStates[ownerName] = UniqueWrite
	}
	bc.activeBorrows[borrowName] = borrowInfo{
		owner:      ownerName,
		kind:       BorrowSpan,
		blockDepth: bc.currentBlockDepth,
		region:     region,
		origin:     origin,
	}
}

// createSubslice creates a conservative derived borrow when exact region facts are unavailable.
func (bc *BorrowChecker) createSubslice(sourceBorrowName, subsliceName string) {
	bc.createSubsliceWithRegion(sourceBorrowName, subsliceName, nil, nil)
}

// createSubsliceWithRegion creates a derived borrow. Writable derivations are
// reborrows: each live child suspends direct use of its parent span, and
// sibling reborrows may coexist only when their regions are statically proven
// pairwise disjoint. Unknown regions fail closed and admit no siblings.
func (bc *BorrowChecker) createSubsliceWithRegion(sourceBorrowName, subsliceName string, newRegion *Region, origin ast.Node) {
	sourceInfo, exists := bc.activeBorrows[sourceBorrowName]
	if !exists {
		bc.addError(origin, fmt.Sprintf("cannot create subslice '%s': source '%s' is not a borrow", borrowDisplayName(subsliceName), sourceBorrowName))
		return
	}
	bc.createDerivedBorrow(sourceBorrowName, subsliceName, newRegion, origin, sourceInfo.kind)
}

func (bc *BorrowChecker) createDerivedBorrow(sourceBorrowName, subsliceName string, newRegion *Region, origin ast.Node, kind borrowKind) {
	sourceInfo := bc.activeBorrows[sourceBorrowName]
	if origin == nil {
		origin = sourceInfo.origin
	}

	if sourceInfo.kind == BorrowSpan {
		siblingNames := make([]string, 0, len(sourceInfo.reborrows))
		siblingRegions := make([]*Region, 0, len(sourceInfo.reborrows))
		for _, siblingName := range sourceInfo.reborrows {
			sibling, ok := bc.activeBorrows[siblingName]
			if !ok || (sibling.kind == BorrowView && kind == BorrowView) {
				continue
			}
			siblingNames = append(siblingNames, siblingName)
			siblingRegions = append(siblingRegions, sibling.region)
		}
		if conflict, ok := admitReborrow(siblingRegions, newRegion); !ok {
			access := "writable"
			if kind == BorrowView {
				access = "read-only"
			}
			siblingName := siblingNames[conflict]
			sibling := bc.activeBorrows[siblingName]
			siblingName = borrowDisplayName(siblingName)
			sourceDisplay := borrowDisplayName(sourceBorrowName)
			if bc.unsafeDepth > 0 {
				// Oak.Unsafe: the unprovable sibling-disjointness obligation
				// is admitted inside an unsafe boundary, not proven.
				d := bc.reportUnsafeAssumption(origin,
					fmt.Sprintf("unsafe assumption: %s reborrow %q is assumed disjoint from live reborrow %q of span %q", access, borrowDisplayName(subsliceName), siblingName, sourceDisplay),
					borrowDisplayName(subsliceName), newRegion, siblingName, sibling.region)
				d.AddNote(fmt.Sprintf("requested region: %s", describeRegion(newRegion)))
				bc.addBorrowContext(d, siblingName, sibling,
					fmt.Sprintf("reborrow %q is still live here", siblingName))
				d.AddNote("Oak cannot prove the reborrowed regions are disjoint; this unsafe block takes responsibility for that fact")
			} else {
				d := bc.reportBorrow(origin, CodeReborrowOverlap,
					fmt.Sprintf("%s reborrow %q may overlap live reborrow %q of span %q", access, borrowDisplayName(subsliceName), siblingName, sourceDisplay))
				d.AddNote(fmt.Sprintf("requested region: %s", describeRegion(newRegion)))
				bc.addBorrowContext(d, siblingName, sibling,
					fmt.Sprintf("reborrow %q is still live here", siblingName))
				if newRegion == nil || sibling.region == nil {
					d.AddNote("Oak could not prove the reborrowed regions are disjoint, so it rejects the alias conservatively")
				}
				d.AddHelp("reborrow statically disjoint regions, or let the live child borrow leave scope first")
				return
			}
		}
		sourceInfo.reborrows = append(sourceInfo.reborrows, subsliceName)
		bc.activeBorrows[sourceBorrowName] = sourceInfo
	}
	bc.activeBorrows[subsliceName] = borrowInfo{
		owner:          sourceInfo.owner,
		origins:        sourceInfo.origins,
		kind:           kind,
		spanBackedView: kind == BorrowView && sourceInfo.ownerKind() == BorrowSpan,
		blockDepth:     bc.currentBlockDepth,
		region:         newRegion,
		origin:         origin,
		parent:         sourceBorrowName,
	}
}

// foreignDisownOperand recognizes `c.disown(b)` and names the buffer
// binding (docs/spec/92-ffi.md section 2.8). A local named `c` would have
// made this an ordinary call, which the typechecker never accepts here.
// custodyTransitionOperand recognizes a call to an extern binding that
// returns a Buffer and names the Buffer binding it moves.
func custodyTransitionOperand(call *ast.InvocationExpression, env *typechecker.TypeEnvironment) (string, bool) {
	callee, isIdent := call.Function.(*ast.Identifier)
	if !isIdent || env == nil {
		return "", false
	}
	// The callee's type is the type of what the call is bound to. A call
	// through a value in scope is typed where it stands: the binder of an
	// arm may carry the name of a function of the package
	// (docs/spec/83-modules.md section 3.4), and the environment holds
	// the function under that name.
	var fn *typechecker.FunctionType
	if call.CheckedBinding == ast.CallValue {
		fn, _ = env.CheckedExpressionType(callee).(*typechecker.FunctionType)
	}
	if fn == nil && (call.CheckedBinding != ast.CallValue || env.CheckedExpressionType(callee) == nil) {
		if scheme, bound := env.Get(callee.Value); bound && scheme != nil {
			fn, _ = scheme.Type.(*typechecker.FunctionType)
		}
	}
	if fn == nil {
		return "", false
	}
	if _, returnsBuffer := fn.ReturnType.(*typechecker.BufferType); !returnsBuffer {
		return "", false
	}
	for i, arg := range call.Arguments {
		owner, isPath := bufferPathOwner(arg)
		if !isPath {
			continue
		}
		if i < len(fn.Parameters) {
			if _, isBuffer := fn.Parameters[i].(*typechecker.BufferType); isBuffer {
				return owner, true
			}
		}
	}
	return "", false
}

func foreignDisownOperand(call *ast.InvocationExpression) (string, bool) {
	// `c.disown(b)` hands a buffer back where the type checker marked the
	// call as the library's (ast.CallLibrary): under a binding named `c` it
	// is a method of the binding's type or a function `disown`, and moves
	// nothing.
	if call.CheckedBinding != ast.CallLibrary {
		return "", false
	}
	access, isAccess := call.Function.(*ast.IndexExpression)
	if !isAccess || len(call.Arguments) != 1 {
		return "", false
	}
	base, isIdent := access.Left.(*ast.Identifier)
	member, memberIsIdent := access.Index.(*ast.Identifier)
	if !isIdent || !memberIsIdent || base.Value != "c" || member.Value != "disown" {
		return "", false
	}
	return bufferPathOwner(call.Arguments[0])
}
