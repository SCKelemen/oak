//go:build !unix

package main

import "os/exec"

func exitSignal(*exec.ExitError) (status, detail string, signaled bool) {
	return "", "", false
}
