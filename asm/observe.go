package asm

import "sync/atomic"

// checkObserver is the function ObserveChecked was last given, or nil.
var checkObserver atomic.Pointer[func(fn *Function, admitted bool)]

// ObserveChecked hands observe every function CheckWithFacts is asked
// about, with whether the seam checker admitted it, until the function it
// returns is called. CheckWithFacts is the door a body the compiler
// lowered comes through (a hand-written unit comes through Check): every
// candidate of the native lane's search, and every instruction realization
// it proposes, before the verifier sees any of them.
//
// It only reads. No finding and no verdict depends on an observer, and
// nothing in a build sets one: the instruction census does
// (asm/census/README.md), to list the instruction forms the lane emits.
// There is one observer at a time, and it is called from the goroutines
// that check, several at once.
func ObserveChecked(observe func(fn *Function, admitted bool)) (stop func()) {
	checkObserver.Store(&observe)
	return func() { checkObserver.Store(nil) }
}
