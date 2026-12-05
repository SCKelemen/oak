package compiler

import (
	"errors"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/ice"
)

// Stage is a typed compiler pipeline result. Go 1.27 generic methods let a
// stage transform into a different result type without package-level helper
// functions, which keeps compiler pipelines readable from left to right.
//
// A stage function is also the scope of the phases it enters (ice.Enter,
// docs/spec/15-diagnostics.md §13.1). Then and Map return to the phase that
// was running before the function when it returns, so a stage used inside
// another phase (a parse during elaboration) leaves that phase in place. A
// panic in the function skips the return, and the internal-error report
// names the phase the function was in.
type Stage[T any] struct {
	value T
	err   error
}

// Value starts a successful stage.
func Value[T any](value T) Stage[T] {
	return Stage[T]{value: value}
}

// Failure starts a failed stage.
func Failure[T any](err error) Stage[T] {
	return Stage[T]{err: err}
}

// Then applies an error-producing transformation. If the current stage has
// already failed, the error is propagated and fn is not called.
func (stage Stage[T]) Then[U any](fn func(T) (U, error)) Stage[U] {
	if stage.err != nil {
		return Failure[U](stage.err)
	}

	outer := ice.Current()
	value, err := fn(stage.value)
	ice.Resume(outer)
	if err != nil {
		return Failure[U](err)
	}
	return Value(value)
}

// Map applies an infallible transformation and may change the result type.
func (stage Stage[T]) Map[U any](fn func(T) U) Stage[U] {
	if stage.err != nil {
		return Failure[U](stage.err)
	}
	outer := ice.Current()
	value := fn(stage.value)
	ice.Resume(outer)
	return Value(value)
}

// Get unwraps the stage at an API boundary.
func (stage Stage[T]) Get() (T, error) {
	return stage.value, asWritten(stage.err)
}

// Err returns the first pipeline error, if any.
func (stage Stage[T]) Err() error {
	return asWritten(stage.err)
}

// writtenError is an error of a stage whose text names a declaration by a
// spelling of the compiler's own, said with the name the program wrote.
type writtenError struct {
	err  error
	text string
}

func (e *writtenError) Error() string { return e.text }
func (e *writtenError) Unwrap() error { return e.err }

// asWritten is what a stage's error says at the boundary: a declaration
// the compiler holds under an internal spelling (ast.BuiltinShadowName,
// ast.GivenUpName, ast.InstanceName, ast.LocalTemplateName) is named as
// the program wrote it. A diagnostic spells its own text when it is made
// (diagnostic.newDiagnostic); a stage may also fail with a plain error
// that no diagnostic carries, a refusal of the codecs or of the Wasm
// lane, and such a text was printed as it stood: `codec: 0own_len is not
// a closed record`. The error itself is kept, so a caller that asks what
// kind of error it holds is answered as before.
func asWritten(err error) error {
	if err == nil {
		return nil
	}
	// Diagnostics are rendered by the command that reads them, each in
	// its own words.
	var diagnosed *DiagnosticError
	if errors.As(err, &diagnosed) {
		return err
	}
	text := err.Error()
	if spelled := ast.SourceSpelling(text); spelled != text {
		return &writtenError{err: err, text: spelled}
	}
	return err
}
