package compiler

// Kernels (docs/spec/56-kernels.md): a function declared with the `kernel`
// marker is held to the kernel subset whether or not Metal output is
// requested, so a kernel that compiles is one the Metal emitter, the C
// backend, the interpreter, and the Lean extraction all agree on. The
// emitter defines the subset (OAK-K0101); this file adds the rules the
// emitter cannot judge alone: every loop the kernel reaches is canonical
// (OAK-K0102) and the kernel reaches no effect and nothing with unknown
// effects (OAK-K0103).

import (
	"errors"
	"fmt"
	"github.com/SCKelemen/oak/hostform"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	// CodeKernelSubset reports a kernel, or a function it reaches, outside
	// the kernel subset, naming the construct.
	CodeKernelSubset = "OAK-K0101"
	// CodeKernelLoop reports a loop without a statically evident bound
	// reachable from a kernel; kernels are strict about termination in every
	// profile.
	CodeKernelLoop = "OAK-K0102"
	// CodeKernelEffect reports a kernel that reaches an effect, or code whose
	// effects the compiler cannot know.
	CodeKernelEffect = "OAK-K0103"
	// CodeKernelIndependence reports a span access the checker cannot prove
	// disjoint across grid positions (docs/spec/56-kernels.md section 6).
	CodeKernelIndependence = "OAK-K0104"
)

// reportKernelBuiltins reports each call of `lane`, `barrier` or
// `simd_shuffle_xor` in a function that is no kernel: the three belong to
// a kernel body (docs/spec/56-kernels.md section 2a, OAK-K0101). The call
// is the builtin's where the checker bound it so (ast.CallIntrinsic); a
// function or a binding of the program under one of the names is called
// by a name of its own (docs/spec/83-modules.md section 3.4). what says
// what the function is instead.
func reportKernelBuiltins(fn *ast.FunctionStatement, name, what string, report func(code string, node ast.Node, format string, args ...interface{})) {
	walkLoweredNodes(fn.Body, func(n ast.Node) {
		call, isCall := n.(*ast.InvocationExpression)
		if !isCall || call.CheckedBinding != ast.CallIntrinsic {
			return
		}
		if id, ok := call.Function.(*ast.Identifier); ok && (id.Value == "lane" || id.Value == "barrier" || id.Value == "simd_shuffle_xor") {
			report(CodeKernelSubset, call, "%s() belongs to a kernel body; %s %s", id.Value, name, what)
		}
	})
}

// analyzeKernels checks every kernel in the specialized program.
func analyzeKernels(program *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	var kernels []*ast.FunctionStatement
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name == nil {
			continue
		}
		if fn.Kernel {
			kernels = append(kernels, fn)
		}
	}
	var diags []*diagnostic.Diagnostic
	report := func(code string, node ast.Node, format string, args ...interface{}) {
		diags = append(diags, diagnostic.NewDiagnosticFromNodeWithCode(node, "compiler", code, fmt.Sprintf(format, args...)))
	}
	if len(kernels) == 0 {
		// A program without a kernel has no kernel body for a lane or a
		// barrier to belong to (docs/spec/56-kernels.md section 2a): a
		// call of one of the three builtins is in a function that is no
		// kernel, as it is in a helper. The rule was asked only of a
		// program that declares a kernel, so `oak vet` accepted
		// `lane(64)` in a program without one, no backend had a lowering
		// for the call, and the build stopped in the C compiler; the
		// interpreter does not know the name either.
		functions, order := effectFunctions(program)
		for _, name := range order {
			if fn := functions[name]; fn != nil && fn.Body != nil {
				reportKernelBuiltins(fn, name, "is no kernel, and the program declares none", report)
			}
		}
		return diags
	}
	// Reach and effects come from the effect analysis' call facts, so the
	// loop and effect rules are reported even when the emitter rejects.
	functions, order := effectFunctions(program)
	facts := map[string]*effectFacts{}
	globals := globalEffectBindings(program, tc)
	for _, name := range order {
		facts[name] = collectEffectFacts(functions[name], functions, globals, tc)
	}
	reach := map[string]string{} // function -> kernel that reaches it
	for _, fn := range kernels {
		queue := []string{fn.Name.Value}
		for len(queue) > 0 {
			name := queue[0]
			queue = queue[1:]
			if _, seen := reach[name]; seen {
				continue
			}
			reach[name] = fn.Name.Value
			if f := facts[name]; f != nil {
				queue = append(queue, f.callees...)
			}
			// A function named as a value (bound to a helper's function
			// parameter) is reached too: its loops are the kernel's.
			if f := functions[name]; f != nil && f.Body != nil {
				walkLoweredNodes(f.Body, func(n ast.Node) {
					if call, ok := n.(*ast.InvocationExpression); ok {
						for _, a := range call.Arguments {
							if id, ok := a.(*ast.Identifier); ok && functions[id.Value] != nil {
								queue = append(queue, id.Value)
							}
						}
					}
				})
			}
		}
	}
	for _, loop := range discipline.UnboundedLoopsWithTypes(program, tc) {
		if kernel, reached := reach[loop.Function]; reached {
			report(CodeKernelLoop, loop.Loop, "kernel %s reaches a loop in %s with no statically evident bound; kernels use the canonical bounded shape (while i < bound with one i = i + k step) in every profile", kernel, loop.Function)
		}
	}
	// Lanes, threadgroup memory, and barriers are the kernel body's
	// (docs/spec/56-kernels.md section 2a): a helper has no lane, and the
	// host form's placement rules hold.
	for _, name := range order {
		fn := functions[name]
		if fn.Kernel || fn.Body == nil {
			continue
		}
		reportKernelBuiltins(fn, name, "is a helper, which runs for one lane at a time and has no group", report)
		walkLoweredNodes(fn.Body, func(n ast.Node) {
			if v, isDeclaration := n.(*ast.VariableDeclaration); isDeclaration && v.Threadgroup {
				report(CodeKernelSubset, v, "threadgroup memory belongs to a kernel body; %s is a helper", name)
			}
		})
	}
	for _, fn := range kernels {
		if err := hostform.Check(fn); err != nil {
			report(CodeKernelSubset, fn.Name, "kernel %s: %v (docs/spec/56-kernels.md section 2a)", fn.Name.Value, err)
		}
	}
	for _, fn := range kernels {
		effects, unknown, path := closureEffects(fn.Name.Value, facts)
		if unknown != "" {
			report(CodeKernelEffect, fn.Name, "kernel %s reaches %s (%s), whose effects the compiler cannot know", fn.Name.Value, unknown, strings.Join(path, " -> "))
			continue
		}
		keys := make([]string, 0, len(effects))
		for k := range effects {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, key := range keys {
			report(CodeKernelEffect, fn.Name, "kernel %s performs %s: %s; a kernel body has no effects", fn.Name.Value, key, strings.Join(effects[key], " -> "))
		}
	}
	if _, err := metal.Emit(program, tc); err != nil {
		// The message names the kernel or helper and the construct.
		node := ast.Node(program)
		for _, fn := range kernels {
			if strings.Contains(err.Error(), "kernel "+fn.Name.Value+":") {
				node = fn.Name
			}
		}
		var independence *metal.IndependenceError
		if errors.As(err, &independence) {
			// The checker names the access that breaks the rule: that is
			// the place (docs/spec/15-diagnostics.md section 10).
			if independence.Node != nil && diagnostic.NodeToRange(independence.Node) != (lsp.Range{}) {
				node = independence.Node
			}
			report(CodeKernelIndependence, node, "kernel: %v; a launch runs positions in any order, so every span access must be at the grid position or within its proven tile (docs/spec/56-kernels.md section 6)", err)
		} else {
			report(CodeKernelSubset, node, "%v", err)
		}
	}
	return diags
}
