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
// The observer is handed the function the verifier and the encoder read
// next, not a copy of it. It must only read it: it must not modify fn or
// anything fn refers to, and it must not keep fn or a part of it after it
// returns. No finding and no verdict depends on an observer.
//
// Nothing in a build sets one. Only tests do: the instruction census
// (asm/census/README.md), to list the instruction forms the lane emits.
// TestNoBuildObservesChecked holds that no file of the module outside its
// tests calls this function, and the census's TestObserverChangesNoBuild
// that a build is the same bytes with the census's observer installed.
//
// There is one observer at a time, and it is called from the goroutines
// that check, several at once. The function returned removes the observer
// it was returned for and no other: called after a later ObserveChecked,
// it leaves the later observer in place.
func ObserveChecked(observe func(fn *Function, admitted bool)) (stop func()) {
	installed := &observe
	checkObserver.Store(installed)
	return func() { checkObserver.CompareAndSwap(installed, nil) }
}
