//go:build unix

package main

import (
	"os/exec"
	"syscall"
)

// exitSignal extracts a Unix termination signal from an ExitError and
// classifies Oak trap signals (SIGTRAP, SIGILL, SIGABRT) separately from
// unexpected crashes (e.g. SIGSEGV, SIGBUS).
func exitSignal(exit *exec.ExitError) (status, detail string, signaled bool) {
	if exit == nil || exit.ProcessState == nil {
		return "", "", false
	}
	ws, ok := exit.ProcessState.Sys().(syscall.WaitStatus)
	if !ok || !ws.Signaled() {
		return "", "", false
	}
	sig := ws.Signal()
	return classifySignal(sig), sig.String(), true
}

func classifySignal(sig syscall.Signal) string {
	switch sig {
	case syscall.SIGTRAP, syscall.SIGILL, syscall.SIGABRT:
		return "trap"
	default:
		return "crash"
	}
}
