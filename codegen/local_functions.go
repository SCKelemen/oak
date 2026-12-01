package codegen

// Functions declared inside a body (docs/spec/90-backend.md section 9).
//
// `add5: (i: u32): u32 = i + u32(5)` inside a body declares a function
// that the rest of its block calls and names as a value. The checker types
// it, the interpreter runs it, and the backend had no case for the
// statement: it wrote a comment in its place. The call reached the C
// compiler as an undeclared name, and where a function of the package had
// the same name, as a call of that function, which built and ran with the
// wrong one.
//
// The backend now emits the declaration as the function it is. Before
// anything reads the program, each such declaration is added to the unit's
// functions under a name of the emitter's own, `0local_<n>`, which is
// `oak_0local_<n>` in C: the name begins with a digit where an Oak name
// would start, so no function of a program can be spelled like it, and two
// functions of one name, declared in two bodies or in two blocks of one,
// are two C functions. From there it is a function of the unit like any
// other: its strings and helpers are collected, its types are defined
// ahead of the bodies, it has a prototype, and its definition is written
// with the others. The program is not changed; the emitter reads a list of
// its own.
//
// The name the program wrote is in scope from its declaration to the end of
// its block, and inside the function itself, as the checker has it. While
// it is in scope it stands for that function wherever the backend asks what
// a name is: the table of the unit's functions answers with the declaration
// (its result type, its variadic parameter), and the symbol written is the
// emitter's (functionSymbol). A function of the package with the same name
// is hidden for as long, as it is in the interpreter.
//
// A function that reads a binding of the function around it is a capture,
// which the checker refuses for the declared form as for a literal
// (OAK-T0401, typechecker/closures.go): nothing reaches here that needs an
// environment. A generic function declared inside a body is a template and
// emits nothing; its instances are functions of the program. An extern
// binding declared inside a body is a function of the unit as well: it has
// no body, its foreign declaration is written with the unit's, and a call
// of the name is a call of the C symbol (docs/spec/92-ffi.md section 2.3).

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// localFunctionState is what the emitter keeps about the functions declared
// inside bodies.
type localFunctionState struct {
	// emitted maps a declaration inside a body to the function of the
	// unit the emitter made of it, and written maps that one back: its
	// calls of itself carry the name the program wrote.
	emitted map[*ast.FunctionStatement]*ast.FunctionStatement
	written map[*ast.FunctionStatement]*ast.FunctionStatement
	// inScope maps a name to the function it stands for in the body being
	// written; undo restores what each name meant before its declaration,
	// newest last, and a block runs the ones it added when it ends.
	inScope map[string]*ast.FunctionStatement
	undo    []func()
	// scopes holds, for each function of emitted, the names in scope
	// where it was declared, itself included: they are in scope in its
	// body. It is recorded when the body around the declaration is
	// written, which is before the function's own, since the emitter's
	// functions follow the program's.
	scopes map[*ast.FunctionStatement]map[string]*ast.FunctionStatement
}

// emittedLocally reports whether a function statement inside a body is one
// the backend makes a function of the unit: a function with a body of its
// own, and an extern binding, whose foreign declaration is written with
// the unit's (docs/spec/92-ffi.md section 2.3). A template, generic or of
// an extensible record, is instantiated by the checker.
func emittedLocally(fn *ast.FunctionStatement) bool {
	return fn != nil && fn.Name != nil && (fn.Body != nil || fn.ExternSymbol != "") && fn.Receiver == nil && len(fn.TypeParams) == 0 && !takesExtensibleRecord(fn)
}

// takesExtensibleRecord reports whether a function has a parameter whose
// type is an extensible record, `{ r | name: u32 }`. Such a function is a
// template of that parameter's type (docs/spec/40-records.md section 15):
// the checker instantiates it for each record it is called with, as it
// does a generic function, and the instances are functions of the program.
// Declared inside a body it was emitted as it stands, with a parameter of
// no C type, and the build stopped in the C compiler.
func takesExtensibleRecord(fn *ast.FunctionStatement) bool {
	for _, parameter := range fn.Parameters {
		if parameter == nil {
			continue
		}
		if record, isRecord := parameter.Type.(*ast.RecordLiteral); isRecord && record.Extension != nil {
			return true
		}
	}
	return false
}

var (
	localFunctionType = reflect.TypeOf(&ast.FunctionStatement{})
	localTokenType    = reflect.TypeOf(token.Token{})
)

// withLocalFunctions returns the program the emitter reads: the program
// itself when no body declares a function, else a copy of its statement
// list followed by one function for each declaration inside a body, in the
// order the declarations are met, a function before the ones declared
// inside it.
func (cg *CodeGenerator) withLocalFunctions(program *ast.Program) *ast.Program {
	cg.local = localFunctionState{}
	if program == nil {
		return program
	}
	var added []ast.Statement
	var find func(value reflect.Value, inside bool)
	find = func(value reflect.Value, inside bool) {
		switch value.Kind() {
		case reflect.Pointer, reflect.Interface:
			if value.IsNil() {
				return
			}
			if value.Type() == localFunctionType {
				fn := value.Interface().(*ast.FunctionStatement)
				if inside && emittedLocally(fn) {
					unit := *fn
					unit.Name = &ast.Identifier{Token: fn.Name.Token, Value: fmt.Sprintf("0local_%d", len(added))}
					if cg.local.emitted == nil {
						cg.local.emitted = make(map[*ast.FunctionStatement]*ast.FunctionStatement)
						cg.local.written = make(map[*ast.FunctionStatement]*ast.FunctionStatement)
					}
					cg.local.emitted[fn] = &unit
					cg.local.written[&unit] = fn
					added = append(added, &unit)
				}
				if fn.Body != nil {
					find(reflect.ValueOf(&fn.Body).Elem(), true)
				}
				return
			}
			find(value.Elem(), inside)
		case reflect.Struct:
			if value.Type() == localTokenType {
				return
			}
			for i := 0; i < value.NumField(); i++ {
				if value.Type().Field(i).IsExported() {
					find(value.Field(i), inside)
				}
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < value.Len(); i++ {
				find(value.Index(i), inside)
			}
		}
	}
	for _, statement := range program.Statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && fn != nil && fn.Body != nil {
			find(reflect.ValueOf(&fn.Body).Elem(), true)
		}
	}
	if len(added) == 0 {
		return program
	}
	unit := *program
	unit.Statements = append(append(make([]ast.Statement, 0, len(program.Statements)+len(added)), program.Statements...), added...)
	return &unit
}

// localFunctionScope opens a block: the names of the functions declared in
// it go out of scope when the returned function runs.
func (cg *CodeGenerator) localFunctionScope() func() {
	mark := len(cg.local.undo)
	return func() {
		for i := len(cg.local.undo) - 1; i >= mark; i-- {
			cg.local.undo[i]()
		}
		cg.local.undo = cg.local.undo[:mark]
	}
}

// bindLocalFunction puts name in scope for a function declared inside a
// body, until the block that is open ends.
func (cg *CodeGenerator) bindLocalFunction(name string, unit *ast.FunctionStatement) {
	if cg.local.inScope == nil {
		cg.local.inScope = make(map[string]*ast.FunctionStatement)
	}
	outerLocal, hadLocal := cg.local.inScope[name]
	outerUnit, hadUnit := cg.programFunctions[name]
	cg.local.inScope[name] = unit
	cg.programFunctions[name] = unit
	// A binding of the body under the same name is hidden with the
	// package's function; the table of locals is the block's own copy.
	delete(cg.localTypes, name)
	cg.local.undo = append(cg.local.undo, func() {
		if hadLocal {
			cg.local.inScope[name] = outerLocal
		} else {
			delete(cg.local.inScope, name)
		}
		if hadUnit {
			cg.programFunctions[name] = outerUnit
		} else {
			delete(cg.programFunctions, name)
		}
	})
}

// declareLocalFunction is the statement that declares a function inside a
// body: nothing is written where it stands, and its name is in scope for
// the rest of the block.
func (cg *CodeGenerator) declareLocalFunction(fn *ast.FunctionStatement) {
	unit, emitted := cg.local.emitted[fn]
	if !emitted {
		return
	}
	cg.bindLocalFunction(fn.Name.Value, unit)
	scope := make(map[string]*ast.FunctionStatement, len(cg.local.inScope))
	for name, bound := range cg.local.inScope {
		scope[name] = bound
	}
	if cg.local.scopes == nil {
		cg.local.scopes = make(map[*ast.FunctionStatement]map[string]*ast.FunctionStatement)
	}
	cg.local.scopes[unit] = scope
}

// enterLocalFunction opens the body of a function the emitter made of a
// declaration inside a body: the names that were in scope where it was
// declared, and its own, are in scope until the returned function runs. For
// any other function it does nothing.
func (cg *CodeGenerator) enterLocalFunction(fn *ast.FunctionStatement) func() {
	written, local := cg.local.written[fn]
	if !local {
		return func() {}
	}
	leave := cg.localFunctionScope()
	scope, recorded := cg.local.scopes[fn]
	if !recorded {
		// The body around the declaration was not written (a function
		// with a lowering of the compiler's own): the function still
		// names itself.
		scope = map[string]*ast.FunctionStatement{written.Name.Value: fn}
	}
	for name, bound := range scope {
		cg.bindLocalFunction(name, bound)
	}
	return leave
}

// functionSymbol is the C symbol of the function a name stands for where
// it is written: the emitter's while a function declared inside the body
// is in scope under the name, else the package's function.
func (cg *CodeGenerator) functionSymbol(name string) string {
	if unit, local := cg.local.inScope[name]; local {
		return cg.cFunctionName(unit.Name.Value)
	}
	return cg.cFunctionName(name)
}

// writtenFunction is the statement the program wrote for a function the
// emitter is defining: the function itself, and for one declared inside a
// body that declaration, whose name its calls of itself carry
// (discipline.SelfTailLoop, discipline.SelfCall).
func (cg *CodeGenerator) writtenFunction(fn *ast.FunctionStatement) *ast.FunctionStatement {
	if written, local := cg.local.written[fn]; local {
		return written
	}
	return fn
}
