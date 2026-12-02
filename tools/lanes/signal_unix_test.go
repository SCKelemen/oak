//go:build unix

package main

import (
	"syscall"
	"testing"
)

func TestClassifySignal(t *testing.T) {
	for _, tc := range []struct {
		sig  syscall.Signal
		want string
	}{
		{syscall.SIGTRAP, "trap"},
		{syscall.SIGILL, "trap"},
		{syscall.SIGABRT, "trap"},
		{syscall.SIGSEGV, "crash"},
		{syscall.SIGBUS, "crash"},
		{syscall.SIGKILL, "crash"},
	} {
		if got := classifySignal(tc.sig); got != tc.want {
			t.Errorf("classifySignal(%v) = %q, want %q", tc.sig, got, tc.want)
		}
	}
}
