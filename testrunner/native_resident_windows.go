//go:build windows

package testrunner

import (
	"os/exec"
	"syscall"
)

// Resident workers fork per case; Windows runs one process per case.
const residentSupported = false

func processGroupAttr() *syscall.SysProcAttr { return nil }

func signalNumber(value int) syscall.Signal { return syscall.Signal(value) }

// stopProcess is the starve test hook, which needs a stop signal.
func stopProcess(cmd *exec.Cmd) {}
