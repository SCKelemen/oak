package compiler

import "github.com/SCKelemen/oak/ast"

// The stages of a compilation that leave a tree behind them, by the names
// a test is told them under (Compilation.stageObserver). Each is a point
// where one pass has finished writing and the next begins to read: the
// tree there is what the rest of the compilation, and at the end every
// lane, takes the program to be. A rule of the tree itself, one that no
// pass may break and that no single pass can be asked about, is held at
// each of these points (compiler/record_fields_test.go).
//
// The order is the order a build runs them in. A stage that does not run
// for a compilation (the source inliner under `oak vet`, the native lane
// without `--native`) is not reported for it.
const (
	// stageParse is the tree as it was parsed: one file by the parser,
	// with its returns and deferred statements lowered, or a package by
	// the module loader, with every package's members under their internal
	// names.
	stageParse = "parse"
	// stageDriverRewrites is the tree after the rewrites a driver adds
	// (Compilation.WithSyntaxRewrite).
	stageDriverRewrites = "driver rewrites"
	// stageBuiltinNames is a bare source after its functions spelled like
	// a builtin took their internal names (compiler/builtin_shadow.go).
	stageBuiltinNames = "builtin names"
	// stagePublicSurface is the copy of the program's own declarations a
	// semantic model keeps for the tools that describe them.
	stagePublicSurface = "public surface"
	// stageStandardLibrary is the tree with the library spliced in.
	stageStandardLibrary = "standard library"
	// The projections and rewrites between the library and the checker,
	// each named for what it lowers.
	stageProtocols         = "protocols"
	stageLiterals          = "literals"
	stageConcurrent        = "concurrent tests"
	stageDerived           = "derived declarations"
	stageLibrarySugar      = "library sugar"
	stageQualifiedVariants = "qualified variants"
	stageTry               = "try"
	stageCapturingLiterals = "capturing literals"
	stageOperatorBinders   = "operator binders"
	stageAsmUnits          = "asm units"
	// stageInline is the tree after the source inliner, and
	// stageSourceCheck the copy of the program as written that it checked
	// first, where that copy is the tree the lanes go on to read.
	stageInline      = "source inliner"
	stageSourceCheck = "source check"
	// stageTypeCheck is the tree the checker accepted, with the instances
	// it made.
	stageTypeCheck = "type check"
	// stageOptimize is the tree after the rewrites that follow
	// specialization, and stageSecondCheck the copy of it a second checker
	// was held to.
	stageOptimize    = "optimizer"
	stageSecondCheck = "second check"
	// stageOperatorCalls is the tree with every bound operator written as
	// the call it denotes.
	stageOperatorCalls = "operator calls"
	// stageNativeBodies is the tree after the native lane read it.
	stageNativeBodies = "native bodies"
	// stageChecked is the tree a semantic model holds: what the borrow
	// checker, the discipline, the effects and the kernels were shown.
	stageChecked = "checked"
	// stageLowered is the tree the lowering hands a backend, and
	// stageEmittedC that tree after the C backend emitted it.
	stageLowered  = "lowered"
	stageEmittedC = "emitted C"
)

// afterStage hands the tree a stage has left to the observer a test set.
func (comp Compilation) afterStage(stage string, root *ast.Program) {
	if comp.stageObserver != nil && root != nil {
		comp.stageObserver(stage, root)
	}
}
