//go:build !unix

package childproc

import (
	"os"
	"os/exec"
	"time"
)

// Without POSIX signals and process groups a child can only be killed,
// and nothing watches over the children of a process that is killed
// itself: the interrupt ends the process and its direct children.

var endSignals = []os.Signal{os.Interrupt}

var endSignal os.Signal = os.Kill

// signalStatus is the status clix gives an interrupted command.
func signalStatus(os.Signal) int { return 130 }

func ownGroup(*exec.Cmd) bool { return false }

func (c *child) signal(os.Signal) { _ = c.cmd.Process.Kill() }

func (*child) settle(<-chan struct{}, time.Duration) {}

func endedBy(error) (os.Signal, bool) { return nil, false }

func termination(os.Signal) Termination { return Termination{} }

type watchdog struct{}

func (*watchdog) started(*supervisor, *child) {}

func (*watchdog) collected(*child) {}
